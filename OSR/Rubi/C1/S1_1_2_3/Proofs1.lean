module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2.Lemmas
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_2_3.Stated
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_2_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_3

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1123c5_proof (I : Interp K) : AntiderivRecHolds I "x"
    rule5.conditions rule5.body rule5.result rule5.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rule5])).2.2
    simpa [eval] using H
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule5,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^4)))=(env "a"+(env "b"*(z^2)))*(env "c"+(env "d"*(z^2))) := by
    linear_combination -(z^2)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rule5,Defined,eval,hp,i2,i3,i4] at hz
    normalise [rule5,Defined,eval,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rule5,Defined,eval,hp,i2,i3,i4,factor,mul_zpow]

theorem rule5_real : rule5.Holds .real := r1123c5_proof Interp.real

theorem rule5_complex : rule5.Holds .complex := r1123c5_proof Interp.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1123c24_proof  (I : Interp K) : AntiderivRecHolds I "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : env "b"*env "c" + -(env "a"*env "d") ≠ 0 := by
    have H := guards (rule24.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rule24,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rule24,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule24,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule24.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule24.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule24,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule24,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((env "b")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((-1):K)*((env "d")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rule24,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rule24,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [rule24,Defined,eval,im,i2,i4]
        obtain ⟨ha,hb⟩ := hs
        generalize eA : env "a" + env "b"*t^2 = A at ha ⊢
        generalize eB : env "c" + env "d"*t^2 = B at hb ⊢
        generalize eD : env "b"*env "c" + -(env "a"*env "d") = det at guard ⊢
        field_simp [ha,hb,guard]
        subst A B det
        ring

theorem rule24_real : rule24.Holds .real := r1123c24_proof _

theorem rule24_complex : rule24.Holds .complex := r1123c24_proof _

end

section
open OSR OSR.Calculus Filter Topology

/-- Native real powers admit a nonzero integrand near 1 for the given
fractional exponent. The printed primitive divides by a*c=0. -/
theorem r1123c16_native_fractional :
    let a : ℝ := 0
    let b : ℝ := 1
    let c : ℝ := 1
    let d : ℝ := 0
    let p : ℝ := -(3/2)
    let q : ℝ := -1
    b*c-a*d≠0 ∧ 2*(p+q+2)+1=0 ∧ a*d*(p+1)+b*c*(q+1)=0 ∧
      (∀ᶠ z : ℝ in 𝓝 1, 0<(a+b*z^2)^p * (c+d*z^2)^q) ∧ a*c=0 := by
  norm_num
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
  positivity

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem checked (I : Interp K) :
    AntiderivHoldsUnder I "x" Toolkit.r1123c18.conditions Toolkit.r1123c18.body Toolkit.r1123c18.result := by
  intro env gs t source
  have zd := gs Toolkit.r1123c18.conditions[0] (by exact List.getElem_mem ..)
  have rel := gs Toolkit.r1123c18.conditions[1] (by exact List.getElem_mem ..)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have two : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  project [Toolkit.r1123c18,Cond.Holds,Defined,eval,im,two] at zd rel
  obtain ⟨j,hj⟩ : ∃ j,I.toInt? (env "p")=some j := by
    cases h : I.toInt? (env "p") with
    | none =>
      have atT := source.self_of_nhds
      project [Toolkit.r1123c18,Defined,eval,h,two] at atT
    | some j => exact ⟨j,rfl⟩
  have pj := (I.toInt?_eq _ _).1 hj
  have jm : I.toInt? (env "p"+1)=some (j+1) := (I.toInt?_eq _ _).2 (by rw [pj];push_cast;ring)
  have eqn : env "a"*env "d"=env "b"*env "c"*(2*(j:K)+3) := by rw [←pj];linear_combination rel
  have an : env "a" ≠ 0 := by
    intro ha
    have bc : env "b"*env "c"≠0 := by simpa [ha] using zd
    have product : env "b"*env "c"*(2*(j:K)+3)=0 := by simpa [ha] using eqn.symm
    have odd := (mul_eq_zero.mp product).resolve_left bc
    have parity : (2*j+3:ℤ)=0 := by apply (Int.cast_injective (α:=K));push_cast;exact odd
    omega
  constructor
  · filter_upwards [source] with z sz
    project [Toolkit.r1123c18,Defined,eval,im,two,hj,jm,an] at sz ⊢
    grind
  · have st := source.self_of_nhds
    project [Toolkit.r1123c18,Defined,eval,im,two,hj,jm] at st ⊢
    exact Toolkit.powerDerivative _ _ _ _ _ _ an eqn (by grind)

theorem rule18_real : rule18.Holds .real := by
  show Toolkit.r1123c18.Holds .real
  exact checked _

theorem rule18_complex : rule18.Holds .complex := by
  show Toolkit.r1123c18.Holds .complex
  exact checked _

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
open Lean.Parser.Tactic
local syntax "reduceSlope" simpArgs : tactic
macro_rules
  | `(tactic| reduceSlope [$xs,*]) => `(tactic| simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, $xs,*])

theorem pairSlope (a b c d t : ℝ) (j : ℤ) (pos : 0<j) (cancel : b*c+a*d=0)
    (F : ℝ → ℝ) (s : HasDerivAt F ((a+b*t^2)^(j-1)*(c+d*t^2)^(j-1)) t) :
    HasDerivAt (fun z => z*(a+b*z^2)^j*(c+d*z^2)^j*(4*(j:ℝ)+1)⁻¹ +
      (4*a*c*(j:ℝ)*(4*(j:ℝ)+1)⁻¹)*F z) ((a+b*t^2)^j*(c+d*t^2)^j) t := by
  have P := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (Toolkit.lp55QuadraticKernels_quadratic a b t)
  have Q := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (Toolkit.lp55QuadraticKernels_quadratic c d t)
  apply (((((hasDerivAt_id' t).mul P).mul Q).mul_const (4*(j:ℝ)+1)⁻¹).add
      (s.const_mul (4*a*c*(j:ℝ)*(4*(j:ℝ)+1)⁻¹))).congr_deriv
  reduceSlope [one_mul]
  have jp : 0<(j:ℝ) := by exact_mod_cast pos
  have den : 4*(j:ℝ)+1≠0 := by positivity
  rw [Toolkit.zpow_eq_zpow_sub_one_mul (a+b*t^2) j pos,Toolkit.zpow_eq_zpow_sub_one_mul (c+d*t^2) j pos]
  generalize (a+b*t^2)^(j-1)=U
  generalize (c+d*t^2)^(j-1)=V
  field_simp [den]
  linear_combination -2*(j:ℝ)*t^2*U*V*cancel

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule6_real : rule6.Holds .real := by
  show Toolkit.pair.Holds .real
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.intValue_real_intCast (-1)
  have st := source.self_of_nhds
  rcases hp : intValue? (env "p") with _ | j
  · project [Toolkit.pair,Defined,eval,Interp.real,recEnv,two,neg,hp] at st
  have pj := (intValue?_eq _ _).1 hp
  have pos := gs Toolkit.pair.conditions[1] (by exact List.getElem_mem ..)
  project [Toolkit.pair,Cond.Holds,Defined,eval,Interp.real,neg] at pos
  have jp : 0<j := by rw [pj] at pos;exact_mod_cast pos
  have step : intValue? (env "p"+ -1)=some (j-1) := (intValue?_eq ..).2 (by rw [pj];push_cast;ring)
  have j0 : ¬j<0 := by omega
  have j1 : ¬j-1<0 := by omega
  have cancel := gs Toolkit.pair.conditions[0] (by exact List.getElem_mem ..)
  project [Toolkit.pair,Cond.Holds,Defined,eval,Interp.real,neg] at cancel
  have denom : 4*env "p"+1≠0 := by linarith
  constructor
  · intro i hi
    have eq : i = ("I1",Toolkit.pair.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [Toolkit.pair,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,denom] at hv ⊢
  · intro Φ slopes
    have sl := slopes Toolkit.pair.integrals[0] (by exact List.getElem_mem ..)
    project [Toolkit.pair,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,denom] at sl
    constructor
    · filter_upwards [source] with v hv
      project [Toolkit.pair,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,denom] at hv ⊢
    · project [Toolkit.pair,Defined,eval,Interp.real,recEnv,two,neg,hp,step,j0,j1,denom] at st ⊢
      have der := pairSlope (env "a") (env "b") (env "c") (env "d") t j jp cancel (Φ "I1") sl
      simpa [pj] using der

end

section
open OSR OSR.Calculus

def rule20_nondegenerate : CRule := {Toolkit.lp55QuadraticRules_affine with
  id := Toolkit.lp55QuadraticRules_affine.id ++ "_nondegenerate"
  conditions := Toolkit.lp55QuadraticRules_affine.conditions ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem affineChecked (I : Interp K) : AntiderivRecHolds I rule20_nondegenerate.x rule20_nondegenerate.conditions rule20_nondegenerate.body rule20_nondegenerate.result rule20_nondegenerate.integrals := by
  intro env gs t source
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have st := source.self_of_nhds
  rcases hp : I.toInt? (env "p") with _ | j
  · project [rule20_nondegenerate,Toolkit.lp55QuadraticRules_affine,Defined,eval,recEnv,two,neg,hp] at st
  have pj := (I.toInt?_eq _ _).1 hp
  have denom := gs rule20_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rule20_nondegenerate,Toolkit.lp55QuadraticRules_affine,Cond.Holds,Defined,eval,neg] at denom
  have bn := gs rule20_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule20_nondegenerate,Toolkit.lp55QuadraticRules_affine,Cond.Holds,Defined,eval,neg] at bn
  have step : I.toInt? (env "p"+1)=some (j+1) := (I.toInt?_eq ..).2 (by rw [pj];push_cast;ring)
  constructor
  · intro i hi
    have eq : i = ("I1",rule20_nondegenerate.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [rule20_nondegenerate,Toolkit.lp55QuadraticRules_affine,Defined,eval,recEnv,two,neg,hp,denom,bn,step] at hv ⊢
    grind
  · intro Φ slopes
    have sl := slopes rule20_nondegenerate.integrals[0] (by exact List.getElem_mem ..)
    project [rule20_nondegenerate,Toolkit.lp55QuadraticRules_affine,Defined,eval,recEnv,two,neg,hp,denom,bn,step] at sl
    constructor
    · filter_upwards [source] with v hv
      project [rule20_nondegenerate,Toolkit.lp55QuadraticRules_affine,Defined,eval,recEnv,two,neg,hp,denom,bn,step] at hv ⊢
      grind
    · project [rule20_nondegenerate,Toolkit.lp55QuadraticRules_affine,Defined,eval,recEnv,two,neg,hp,denom,bn,step] at st ⊢
      have der := Toolkit.affineSlope (env "a") (env "b") (env "c") (env "d") t j bn (by simpa [←pj] using denom) st (Φ "I1") sl
      simpa [pj] using der

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real := affineChecked .real

theorem rule20_nondegenerate_complex : rule20_nondegenerate.Holds .complex := affineChecked .complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def coeff (b d m : K) (s : String) : K :=
  if s="b" then b else if s="d" then d else if s="m" then m else 1

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.3 #28: rewriting as the same integral. -/
theorem rubi1123r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions
      rule11.body rule11.result
      rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule11_fractional_real : rule11.HoldsF .real :=
  rubi1123r28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  rubi1123r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.3 #33: raising `p` by 1. -/
theorem rubi1123r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body
        rule17.result
      rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hk2, hn3, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2) hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (q + 1) = P.pow (c + d * t ^ 2) q * (c + d * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hz2 : c + d * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  have hk : b * d * (2 * (p + q + 2) + 1) = 0 := by
    simpa only [mul_eq_zero] using hk1
  linear_combination -(W3 * W4 * t ^ 2 * (a + b * t ^ 2)) * hk

theorem rule17_fractional_real : rule17.HoldsF .real
  :=
  rubi1123r33_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule17_fractional_complex : rule17.HoldsF
  .complex :=
  rubi1123r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1123r24` with the condition `a ≠ 0`. -/
def rule7_nondegenerate : CRule :=
  { rule7 with
    id := rule7.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.3 #24: raising `p` by 1. -/
theorem rubi1123r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
        rule7_nondegenerate.result
      rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, rule7, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hz2 : c + d * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real
  :=
  rubi1123r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF
  .complex :=
  rubi1123r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1123r30` with the condition `a ≠ 0`. -/
def rule13_nondegenerate : CRule :=
  { rule13 with
    id := rule13.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .gt (.var "q") (.int 0),
    .ne (.var "p") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.3 #30: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi1123r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body
        rule13_nondegenerate.result
      rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, rule13, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1, ho1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t ^ 2) (q + (-1)) = P.pow (c + d * t ^ 2) q / (c + d * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (c + d * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hz2 : c + d * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real
  :=
  rubi1123r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF
  .complex :=
  rubi1123r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.raiseRule _root_.OSR.Rubi.S1_1_2_2.rule2 _root_.OSR.Rubi.S1_1_2_2.rule3
  _root_.OSR.Toolkit.lp55QuadraticRules_affine _root_.OSR.Rubi.S1_1_2_5.rule10 _root_.OSR.Rubi.S1_1_2_5.rule31 _root_.OSR.Rubi.S1_1_2_5.rule32
  _root_.OSR.Rubi.S1_1_2_6.rule7 _root_.OSR.Rubi.S1_1_2_6.rule13 _root_.OSR.Rubi.S1_1_2_6.rule14
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.3 #5: `(a + b x^2)^p (c + d x^2)^p = (a c + b d x^4)^p` when `b c + a d = 0`. -/
theorem r1123c5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body
      rule5.result rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * P.pow x 4 = (a + b * x ^ 2) * (c + d * x ^ 2) := by
    rw [show P.pow x 4 = x ^ 4 by exact_mod_cast K.pow_int x 4]
    linear_combination -x ^ 2 * hrel
  have hp (x : 𝕜) := product a c b d (x ^ 2) p h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨(hA.and hC).mono fun x h => (hp x h.1 h.2).1, fun Φ h3 => ?_⟩
  rwa [(hp t hA.self_of_nhds hC.self_of_nhds).2] at h3

theorem rule5_fractional_real : rule5.HoldsF .real :=
  r1123c5_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_product

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  r1123c5_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_product

omit [CharZero 𝕜] in
/-- 1.1.2.3 #6: lowering both exponents when `b c + a d = 0`. -/
theorem pair_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" Toolkit.pair.conditions Toolkit.pair.body
      Toolkit.pair.result Toolkit.pair.integrals := by
  intro env hcs t hF
  simp [Toolkit.pair, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hp⟩ := hcs
  obtain ⟨-, -, h4⟩ := (signs p).1 hp
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  refine ⟨⟨hA.mono fun x h => K.defined_add_neg_one h, hC.mono fun x h =>
    K.defined_add_neg_one h⟩, fun Φ h1 => ⟨⟨⟨hA, hC⟩, Or.inl h4⟩, ?_⟩⟩
  refine (((((hasDerivAt_id' t).mul (Toolkit.hasDerivAt_pow_even_quadratic K hA.self_of_nhds)).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hC.self_of_nhds)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one p hA0, K.pow_add_neg_one p hC0]
  have key : (a + b * t ^ 2) * (c + d * t ^ 2) + 2 * p * t ^ 2 *
      (b * (c + d * t ^ 2) + d * (a + b * t ^ 2)) + 4 * a * c * p =
        (a + b * t ^ 2) * (c + d * t ^ 2) * (4 * p + 1) := by
    linear_combination -2 * p * t ^ 2 * hrel
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c + d * t ^ 2) p = V
  trans U * V * ((a + b * t ^ 2) * (c + d * t ^ 2) + 2 * p * t ^ 2 *
      (b * (c + d * t ^ 2) + d * (a + b * t ^ 2)) + 4 * a * c * p) /
        ((a + b * t ^ 2) * (c + d * t ^ 2) * (4 * p + 1))
  · generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t ^ 2 = w at hC0 ⊢
    generalize hs : 4 * p + 1 = s at h4 ⊢
    field_simp
    ring
  · rw [key]
    generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t ^ 2 = w at hC0 ⊢
    generalize hs : 4 * p + 1 = s at h4 ⊢
    field_simp

theorem rule6_fractional_real : rule6.HoldsF .real := by
  show Toolkit.pair.HoldsF .real
  exact pair_holdsF Interp.real PowerExt.real PowerCalc.real S1_1_2.real_signs

theorem rule6_fractional_complex : rule6.HoldsF .complex := by
  show Toolkit.pair.HoldsF .complex
  exact pair_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_sign_exclusions

omit [CharZero 𝕜] in
/-- 1.1.2.3 #20: reducing `c + d x^2` to a constant. -/
theorem affineFixed_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions rule20_nondegenerate.body
      rule20_nondegenerate.result rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hp, hb⟩ := hcs
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hFi := hF.mono fun x h => K.defined_add_one h
  refine ⟨hF, fun Φ h1 => ⟨⟨hFi, Or.inl ⟨hb, hp⟩⟩, ?_⟩⟩
  refine (((((hasDerivAt_id' t).const_mul d).mul (Toolkit.hasDerivAt_pow_even_quadratic K hFi.self_of_nhds)).mul_const
    _).add (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  generalize hs : 2 * p + 3 = s at hp ⊢
  generalize hz : a + b * t ^ 2 = z at hF0 ⊢
  field_simp
  subst hz hs
  ring

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  affineFixed_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  affineFixed_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.2.3 #16: at `a = d = 0`, `b = c = 1`, `p = -3/2`, `q = -1` and `x = 1` the integrand is a
power of `1`, but the result divides by `a c`. -/
theorem rule16_fractional_counterexample_real : ¬rule16.HoldsF .real := by
  show ¬Toolkit.r1123c16.HoldsF .real
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else if
    s = "q" then -1 else 1
  have hcs : ∀ c ∈ Toolkit.r1123c16.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Toolkit.r1123c16, CondF, DefinedF, evalF, env,
      PowerExt.real, Interp.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Toolkit.r1123c16.body := by
    simp [Toolkit.r1123c16, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _,
      S1_1_2.real_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Toolkit.r1123c16, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update] at hG
  exact S1_1_2.neg_one_neg hG

/-- The same constants over `ℂ`. -/
theorem rule16_fractional_counterexample_complex : ¬rule16.HoldsF .complex := by
  show ¬Toolkit.r1123c16.HoldsF .complex
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else if
    s = "q" then -1 else 1
  have hcs : ∀ c ∈ Toolkit.r1123c16.conditions, CondF Interp.complex PowerExt.complex env c :=
    by
    simp [Toolkit.r1123c16, CondF, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Toolkit.r1123c16.body := by
    simp [Toolkit.r1123c16, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _,
      S1_1_2.complex_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Toolkit.r1123c16, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  exact S1_1_2.neg_one_neg hG

/-- 1.1.2.3 #18: the same constants. -/
theorem rule18_fractional_counterexample_real : ¬rule18.HoldsF .real := by
  show ¬Toolkit.r1123c18.HoldsF .real
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else 1
  have hcs : ∀ c ∈ Toolkit.r1123c18.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Toolkit.r1123c18, CondF, DefinedF, evalF, env,
      PowerExt.real, Interp.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Toolkit.r1123c18.body := by
    simp [Toolkit.r1123c18, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _,
      S1_1_2.real_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Toolkit.r1123c18, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update] at hG
  exact S1_1_2.neg_one_neg hG

/-- The same constants over `ℂ`. -/
theorem rule18_fractional_counterexample_complex : ¬rule18.HoldsF .complex := by
  show ¬Toolkit.r1123c18.HoldsF .complex
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else 1
  have hcs : ∀ c ∈ Toolkit.r1123c18.conditions, CondF Interp.complex PowerExt.complex env c :=
    by
    simp [Toolkit.r1123c18, CondF, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Toolkit.r1123c18.body := by
    simp [Toolkit.r1123c18, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _,
      S1_1_2.complex_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Toolkit.r1123c18, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  exact S1_1_2.neg_one_neg hG

end

end OSR.Rubi.S1_1_2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_3.rule20_complex : OSR.Rubi.S1_1_2_3.rule20.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_2_3.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_3.rule20, OSR.Rubi.S1_1_2_3.rule20_nondegenerate, OSR.Toolkit.lp55QuadraticRules_affine]) (by simp)
    OSR.Rubi.S1_1_2_3.rule20_nondegenerate_complex

theorem OSR.Rubi.S1_1_2_3.rule20_fractional_complex : OSR.Rubi.S1_1_2_3.rule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_3.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_3.rule20, OSR.Rubi.S1_1_2_3.rule20_nondegenerate, OSR.Toolkit.lp55QuadraticRules_affine]) (by simp)
    OSR.Rubi.S1_1_2_3.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_3.rule20_fractional_real : OSR.Rubi.S1_1_2_3.rule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_3.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_3.rule20, OSR.Rubi.S1_1_2_3.rule20_nondegenerate, OSR.Toolkit.lp55QuadraticRules_affine]) (by simp)
    OSR.Rubi.S1_1_2_3.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_3.rule20_real : OSR.Rubi.S1_1_2_3.rule20.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_3.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_3.rule20, OSR.Rubi.S1_1_2_3.rule20_nondegenerate, OSR.Toolkit.lp55QuadraticRules_affine]) (by simp)
    OSR.Rubi.S1_1_2_3.rule20_nondegenerate_real

theorem OSR.Rubi.S1_1_2_3.rule7_fractional_complex : OSR.Rubi.S1_1_2_3.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_3.rule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_3.rule7, OSR.Rubi.S1_1_2_3.rule7_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_3.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_3.rule7_fractional_real : OSR.Rubi.S1_1_2_3.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_3.rule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_3.rule7, OSR.Rubi.S1_1_2_3.rule7_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_3.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_3.rule13_fractional_complex : OSR.Rubi.S1_1_2_3.rule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_3.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_3.rule13, OSR.Rubi.S1_1_2_3.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_3.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_3.rule13_fractional_real : OSR.Rubi.S1_1_2_3.rule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_3.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_3.rule13, OSR.Rubi.S1_1_2_3.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_3.rule13_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a * d / c * d⁻¹ ≠ 0 := by
    rw [show a * d / c * d⁻¹ = (a) / (c) by (field_simp)]
    exact div_ne_zero (H2) (H6)
  have hz1 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := a * d / c * d⁻¹) (e := (k1 : 𝕜)) (r := a ^ k1 * (c ^ k1)⁻¹) k1 (hn1)
      (by ring) (by
      rw [show a * d / c * d⁻¹ = a * c ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul c,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2]
  have hn2 : P.pow x n * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.int_pow (v := a + a * d / c * P.pow x n) (e := (k1 : 𝕜)) (r := a ^ k1
      * (P.pow x n * d + c) ^ k1 * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + a * d / c * P.pow x n = a * (P.pow x n * d + c)
          * c ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul c, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hb1 : (c + d * P.pow x n) ^ k1 = (P.pow x n * d + c) ^ k1 := by
    rw [show c + d * P.pow x n = (P.pow x n * d + c) by ring, ]
  have hp3 := L.shift (v := c + d * P.pow x n) (e := (k1 : 𝕜) + q) (r := P.pow (c + d
      * P.pow x n) q * (P.pow x n * d + c) ^ k1) 1 k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨H9, hp3.1⟩, ⟨H7, hp1.1⟩, ?_⟩
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear Laws.complex

theorem rule3_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨hq, ⟨hd, hb⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  have h3 : a + b * P.pow x n = b * d⁻¹ * (c + d * P.pow x n) := by
    field_simp
    linear_combination -hq
  rw [h3] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ p (.inr hb) h1
  have p1 := L.shift₂ (e := p + q) 1 1 0 h5 h2.2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨⟨h0, p1.1⟩, ⟨hd, h4⟩, by ring⟩

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_linear NearLaws.real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_linear NearLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, -, H2, H3, H4, H5, H6⟩ := hc
  have H7 : p + 1 ≠ 0 := fun h => by
    obtain rfl : p = -1 := by linear_combination h
    rcases Ho1 with h1 | ⟨k, hk⟩
    · exact O.combination _ _ _ _ 1 0 0 (by decide) h1 h1 (by push_cast; ring)
    · have h2 : ((2 * k + 1 : ℤ) : 𝕜) = 0 := by push_cast; linear_combination (-2) * hk
      have h3 : 2 * k + 1 = 0 := by exact_mod_cast h2
      omega
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp1.1, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H7)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H7)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real .real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule18` with the condition `a ≠ 0`, which is necessary: for `a = 0` the result divides by 0. -/
def rule18_nondegenerate : CRule := {rule18 with
  id := rule18.id ++ "_nondegenerate"
  conditions := rule18.conditions ++ [.ne (.var "a") (.int 0)]}

theorem rule18_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions rule18_nondegenerate.body
        rule18_nondegenerate.result rule18_nondegenerate.integrals := by
  refine L.reduction (derivative% rule18_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18_nondegenerate, rule18, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, hq1, H4⟩ := hc
  have H2 : b ≠ 0 := fun h => H1 (by linear_combination -hq1 - 2 * c * (p + 1) * h)
  have H3 : c ≠ 0 := fun h => H1 (by linear_combination -hq1 - 2 * b * (p + 1) * h)
  have hn1 : (-1) * 2 * b * c ≠ 0 := by
    rw [show (-1) * 2 * b * c = (-2) * b * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  obtain rfl : p = (-(a * d) + 3 * b * c) / ((-1) * 2 * b * c) := (eq_div_iff (hn1)).2
      (by linear_combination hq1)
  have hp1 := L.shift (v := a + b * x ^ 2) (e := (-(a * d) + 3 * b * c) / ((-1) * 2 * b * c) + 1)
      (r := P.pow (a + b * x ^ 2) ((-(a * d) + 3 * b * c) / ((-1) * 2 * b * c)) *
      (a + b * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := (-(a * d) + 3 * b * c) /
      ((-1) * 2 * b * c) + 1 + -1) (r := P.pow (a + b * x ^ 2) ((-(a * d) + 3 * b * c) /
      ((-1) * 2 * b * c))) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, H4⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) ((-(a * d) + 3 * b * c) / ((-1) * 2 * b * c)) = X1 at *
  field_simp
  ring

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
    (rule18_nondegenerate_reduction Laws.real).noIntegrals

theorem rule18_nondegenerate_fractional_complex : rule18_nondegenerate.HoldsF .complex :=
    (rule18_nondegenerate_reduction Laws.complex).noIntegrals

end

end OSR.Rubi.S1_1_2_3
