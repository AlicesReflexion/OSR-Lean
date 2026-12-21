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
public import OSR.Handoff.Lp41ShiftedPower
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
public import OSR.Toolkit.LocalSimp.RealSourcesC
public import OSR.Toolkit.Lp40AlgebraFolds
public import OSR.Toolkit.Lp51Algebra
public import OSR.Toolkit.Lp51AlgebraEmpty
public import OSR.Toolkit.Lp52Algebra
public import OSR.Toolkit.Lp52AlgebraPower
public import OSR.Toolkit.Lp54QuadraticRules
public import OSR.Toolkit.Lp55QuadraticKernels
public import OSR.Toolkit.Lp55QuadraticRules
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_1_2_Even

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
  apply Toolkit.lp40AlgebraFolds_residual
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

theorem r1123c16_real_empty (env : String → ℝ) (gs : ∀ c ∈ Toolkit.r1123c16.conditions, c.Holds Interp.real env) (z : ℝ) :
    ¬ Defined Interp.real (Function.update env "x" z) Toolkit.r1123c16.body := Toolkit.empty _ env gs z

theorem r1123c16_complex_empty (env : String → ℂ) (gs : ∀ c ∈ Toolkit.r1123c16.conditions, c.Holds Interp.complex env) (z : ℂ) :
    ¬ Defined Interp.complex (Function.update env "x" z) Toolkit.r1123c16.body := Toolkit.empty _ env gs z

theorem rule16_real : rule16.Holds .real := by
  show Toolkit.r1123c16.Holds .real
  intro env gs t source
  exact (r1123c16_real_empty env gs t source.self_of_nhds).elim

theorem rule16_complex : rule16.Holds .complex := by
  show Toolkit.r1123c16.Holds .complex
  intro env gs t source
  exact (r1123c16_complex_empty env gs t source.self_of_nhds).elim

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

/-- counterexample: with a = 1, d = 1, p = -2 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR2.r30_counterexample_real). -/
theorem rule19_counterexample_real : ¬ rule19.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule19.conditions rule19.body rule19.result rule19.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℝ) else if s = "d" then (1 : ℝ) else if s = "p" then (-2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule19, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule19, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule19.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (1 : ℝ) else if s = "d" then (1 : ℝ) else if s = "p" then (-2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule19, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule19, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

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
  rw [Toolkit.previous (a+b*t^2) j pos,Toolkit.previous (c+d*t^2) j pos]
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
  have two : intValue? (2:ℝ)=some 2 := by simpa using S1_1_2.iv 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using S1_1_2.iv (-1)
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

/-- The nonzero coefficient is forced by the first explicit reciprocal of the result. -/
theorem affine_necessary (I : Interp K) (env : String → K) (v : K) (Φ : String → K → K)
    (hg : Defined I (recEnv env ["I1"] Φ "x" v) Toolkit.lp55QuadraticRules_affine.result) : env "b"≠0 := by
  obtain ⟨_,_,k,hk,hn⟩ := hg.1.2
  have ee : (-1:K)=(k:K) := by simpa [Toolkit.lp55QuadraticRules_affine,eval] using (I.toInt?_eq ..).1 hk
  have km : k = -1 := by exact_mod_cast ee.symm
  have nonzero := hn (by omega)
  intro hb
  apply nonzero
  simp [eval,recEnv,hb]

theorem affineFalse (I : Interp K) : ¬ AntiderivRecHolds I Toolkit.lp55QuadraticRules_affine.x Toolkit.lp55QuadraticRules_affine.conditions
    Toolkit.lp55QuadraticRules_affine.body Toolkit.lp55QuadraticRules_affine.result Toolkit.lp55QuadraticRules_affine.integrals := by
  let env : String → K := coeff 0 1 0
  let B := eval I (Function.update env "x" 1) Toolkit.lp55QuadraticRules_affine.integrals[0].2
  let Φ : String → K → K := fun _ x => x*B
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine not_antiderivRecHolds_result env (1:K) ?_ ?_ Φ ?_ ?_
  · projectNum [Toolkit.lp55QuadraticRules_affine,Cond.Holds,Defined,eval,env,coeff]
  · filter_upwards with v
    projectNum [Toolkit.lp55QuadraticRules_affine,Defined,eval,two,one,env,coeff]
  · intro i hi
    have eq : i = ("I1",Toolkit.lp55QuadraticRules_affine.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    change HasDerivAt (fun x : K => x*B) B 1
    simpa only [one_mul] using (hasDerivAt_id' (1:K)).mul_const B
  · intro hg
    exact affine_necessary I env 1 Φ hg (by simp [env,coeff])

/-- counterexample: a=c=d=p=x=1 and b=0 give source 2 and an explicit zero denominator in the result. -/
theorem rule20_counterexample_real : ¬ rule20.Holds .real := by
  show ¬ Toolkit.lp55QuadraticRules_affine.Holds .real
  exact affineFalse .real

/-- counterexample: a=c=d=p=x=1 and b=0 give source 2 and an explicit zero denominator in the result. -/
theorem rule20_counterexample_complex : ¬ rule20.Holds .complex := by
  show ¬ Toolkit.lp55QuadraticRules_affine.Holds .complex
  exact affineFalse .complex

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx2.r30_counterexample_complex). -/
theorem rule19_counterexample_complex : ¬ rule19.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule19.conditions rule19.body rule19.result rule19.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℂ) else if s = "d" then (1 : ℂ) else if s = "p" then (-2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (1 : ℂ) else if s = "d" then (1 : ℂ) else if s = "p" then (-2 : ℂ) else 0) (1 : ℂ) rule19.body (by simp [rule19, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_1.lp62Cx2_cx_sqrt_eq_zero, S1_1.lp62Cx2_cx_sqrt_one, S1_1.lp62Cx2_cx_sqrt_2, S1_1.lp62Cx2_cx_sqrt_inv_2, S1_1.lp62Cx2_cx_sqrt_3, S1_1.lp62Cx2_cx_sqrt_inv_3, S1_1.lp62Cx2_cx_sqrt_4, S1_1.lp62Cx2_cx_sqrt_inv_4, S1_1.lp62Cx2_cx_sqrt_5, S1_1.lp62Cx2_cx_sqrt_inv_5, S1_1.lp62Cx2_cx_sqrt_6, S1_1.lp62Cx2_cx_sqrt_inv_6, S1_1.lp62Cx2_cx_sqrt_7, S1_1.lp62Cx2_cx_sqrt_inv_7, S1_1.lp62Cx2_cx_sqrt_8, S1_1.lp62Cx2_cx_sqrt_inv_8, S1_1.lp62Cx2_cx_sqrt_9, S1_1.lp62Cx2_cx_sqrt_inv_9, S1_1.lp62Cx2_cx_sqrt_10, S1_1.lp62Cx2_cx_sqrt_inv_10, S1_1.lp62Cx2_cx_sqrt_11, S1_1.lp62Cx2_cx_sqrt_inv_11, S1_1.lp62Cx2_cx_sqrt_12, S1_1.lp62Cx2_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_1.lp62Cx2_cx_sqrt_eq_zero, S1_1.lp62Cx2_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_1.lp62Cx2_cx_sqrt_2, S1_1.lp62Cx2_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_1.lp62Cx2_cx_sqrt_3, S1_1.lp62Cx2_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_1.lp62Cx2_cx_sqrt_4, S1_1.lp62Cx2_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_1.lp62Cx2_cx_sqrt_5, S1_1.lp62Cx2_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_1.lp62Cx2_cx_sqrt_6, S1_1.lp62Cx2_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_1.lp62Cx2_cx_sqrt_7, S1_1.lp62Cx2_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_1.lp62Cx2_cx_sqrt_8, S1_1.lp62Cx2_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_1.lp62Cx2_cx_sqrt_9, S1_1.lp62Cx2_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_1.lp62Cx2_cx_sqrt_10, S1_1.lp62Cx2_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_1.lp62Cx2_cx_sqrt_11, S1_1.lp62Cx2_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_1.lp62Cx2_cx_sqrt_12, S1_1.lp62Cx2_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule19, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_1.lp62Cx2_cx_sqrt_eq_zero, S1_1.lp62Cx2_cx_sqrt_one, S1_1.lp62Cx2_cx_sqrt_2, S1_1.lp62Cx2_cx_sqrt_inv_2, S1_1.lp62Cx2_cx_sqrt_3, S1_1.lp62Cx2_cx_sqrt_inv_3, S1_1.lp62Cx2_cx_sqrt_4, S1_1.lp62Cx2_cx_sqrt_inv_4, S1_1.lp62Cx2_cx_sqrt_5, S1_1.lp62Cx2_cx_sqrt_inv_5, S1_1.lp62Cx2_cx_sqrt_6, S1_1.lp62Cx2_cx_sqrt_inv_6, S1_1.lp62Cx2_cx_sqrt_7, S1_1.lp62Cx2_cx_sqrt_inv_7, S1_1.lp62Cx2_cx_sqrt_8, S1_1.lp62Cx2_cx_sqrt_inv_8, S1_1.lp62Cx2_cx_sqrt_9, S1_1.lp62Cx2_cx_sqrt_inv_9, S1_1.lp62Cx2_cx_sqrt_10, S1_1.lp62Cx2_cx_sqrt_inv_10, S1_1.lp62Cx2_cx_sqrt_11, S1_1.lp62Cx2_cx_sqrt_inv_11, S1_1.lp62Cx2_cx_sqrt_12, S1_1.lp62Cx2_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_1.lp62Cx2_cx_sqrt_eq_zero, S1_1.lp62Cx2_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_1.lp62Cx2_cx_sqrt_2, S1_1.lp62Cx2_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_1.lp62Cx2_cx_sqrt_3, S1_1.lp62Cx2_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_1.lp62Cx2_cx_sqrt_4, S1_1.lp62Cx2_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_1.lp62Cx2_cx_sqrt_5, S1_1.lp62Cx2_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_1.lp62Cx2_cx_sqrt_6, S1_1.lp62Cx2_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_1.lp62Cx2_cx_sqrt_7, S1_1.lp62Cx2_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_1.lp62Cx2_cx_sqrt_8, S1_1.lp62Cx2_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_1.lp62Cx2_cx_sqrt_9, S1_1.lp62Cx2_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_1.lp62Cx2_cx_sqrt_10, S1_1.lp62Cx2_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_1.lp62Cx2_cx_sqrt_11, S1_1.lp62Cx2_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_1.lp62Cx2_cx_sqrt_12, S1_1.lp62Cx2_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule19.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (1 : ℂ) else if s = "d" then (1 : ℂ) else if s = "p" then (-2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule19, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_1.lp62Cx2_cx_sqrt_eq_zero, S1_1.lp62Cx2_cx_sqrt_one, S1_1.lp62Cx2_cx_sqrt_2, S1_1.lp62Cx2_cx_sqrt_inv_2, S1_1.lp62Cx2_cx_sqrt_3, S1_1.lp62Cx2_cx_sqrt_inv_3, S1_1.lp62Cx2_cx_sqrt_4, S1_1.lp62Cx2_cx_sqrt_inv_4, S1_1.lp62Cx2_cx_sqrt_5, S1_1.lp62Cx2_cx_sqrt_inv_5, S1_1.lp62Cx2_cx_sqrt_6, S1_1.lp62Cx2_cx_sqrt_inv_6, S1_1.lp62Cx2_cx_sqrt_7, S1_1.lp62Cx2_cx_sqrt_inv_7, S1_1.lp62Cx2_cx_sqrt_8, S1_1.lp62Cx2_cx_sqrt_inv_8, S1_1.lp62Cx2_cx_sqrt_9, S1_1.lp62Cx2_cx_sqrt_inv_9, S1_1.lp62Cx2_cx_sqrt_10, S1_1.lp62Cx2_cx_sqrt_inv_10, S1_1.lp62Cx2_cx_sqrt_11, S1_1.lp62Cx2_cx_sqrt_inv_11, S1_1.lp62Cx2_cx_sqrt_12, S1_1.lp62Cx2_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_1.lp62Cx2_cx_sqrt_eq_zero, S1_1.lp62Cx2_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_1.lp62Cx2_cx_sqrt_2, S1_1.lp62Cx2_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_1.lp62Cx2_cx_sqrt_3, S1_1.lp62Cx2_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_1.lp62Cx2_cx_sqrt_4, S1_1.lp62Cx2_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_1.lp62Cx2_cx_sqrt_5, S1_1.lp62Cx2_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_1.lp62Cx2_cx_sqrt_6, S1_1.lp62Cx2_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_1.lp62Cx2_cx_sqrt_7, S1_1.lp62Cx2_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_1.lp62Cx2_cx_sqrt_8, S1_1.lp62Cx2_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_1.lp62Cx2_cx_sqrt_9, S1_1.lp62Cx2_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_1.lp62Cx2_cx_sqrt_10, S1_1.lp62Cx2_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_1.lp62Cx2_cx_sqrt_11, S1_1.lp62Cx2_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_1.lp62Cx2_cx_sqrt_12, S1_1.lp62Cx2_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule19, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_1.lp62Cx2_cx_sqrt_eq_zero, S1_1.lp62Cx2_cx_sqrt_one, S1_1.lp62Cx2_cx_sqrt_2, S1_1.lp62Cx2_cx_sqrt_inv_2, S1_1.lp62Cx2_cx_sqrt_3, S1_1.lp62Cx2_cx_sqrt_inv_3, S1_1.lp62Cx2_cx_sqrt_4, S1_1.lp62Cx2_cx_sqrt_inv_4, S1_1.lp62Cx2_cx_sqrt_5, S1_1.lp62Cx2_cx_sqrt_inv_5, S1_1.lp62Cx2_cx_sqrt_6, S1_1.lp62Cx2_cx_sqrt_inv_6, S1_1.lp62Cx2_cx_sqrt_7, S1_1.lp62Cx2_cx_sqrt_inv_7, S1_1.lp62Cx2_cx_sqrt_8, S1_1.lp62Cx2_cx_sqrt_inv_8, S1_1.lp62Cx2_cx_sqrt_9, S1_1.lp62Cx2_cx_sqrt_inv_9, S1_1.lp62Cx2_cx_sqrt_10, S1_1.lp62Cx2_cx_sqrt_inv_10, S1_1.lp62Cx2_cx_sqrt_11, S1_1.lp62Cx2_cx_sqrt_inv_11, S1_1.lp62Cx2_cx_sqrt_12, S1_1.lp62Cx2_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_1.lp62Cx2_cx_sqrt_eq_zero, S1_1.lp62Cx2_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_1.lp62Cx2_cx_sqrt_2, S1_1.lp62Cx2_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_1.lp62Cx2_cx_sqrt_3, S1_1.lp62Cx2_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_1.lp62Cx2_cx_sqrt_4, S1_1.lp62Cx2_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_1.lp62Cx2_cx_sqrt_5, S1_1.lp62Cx2_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_1.lp62Cx2_cx_sqrt_6, S1_1.lp62Cx2_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_1.lp62Cx2_cx_sqrt_7, S1_1.lp62Cx2_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_1.lp62Cx2_cx_sqrt_8, S1_1.lp62Cx2_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_1.lp62Cx2_cx_sqrt_9, S1_1.lp62Cx2_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_1.lp62Cx2_cx_sqrt_10, S1_1.lp62Cx2_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_1.lp62Cx2_cx_sqrt_11, S1_1.lp62Cx2_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_1.lp62Cx2_cx_sqrt_12, S1_1.lp62Cx2_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
attribute [local simp] _root_.OSR.Toolkit.realSourcesC_sin_one_pos _root_.OSR.Toolkit.realSourcesC_intAtP9 _root_.OSR.Toolkit.realSourcesC_intAtP8 _root_.OSR.Toolkit.realSourcesC_intAtP7 _root_.OSR.Toolkit.realSourcesC_intAtP6 _root_.OSR.Toolkit.realSourcesC_intAtP5 _root_.OSR.Toolkit.realSourcesC_intAtP4 _root_.OSR.Toolkit.realSourcesC_intAtP3 _root_.OSR.Toolkit.realSourcesC_intAtP2 _root_.OSR.Toolkit.realSourcesC_intAtP1 _root_.OSR.Toolkit.realSourcesC_intAtP0 _root_.OSR.Toolkit.realSourcesC_intAtN8 _root_.OSR.Toolkit.realSourcesC_intAtN7 _root_.OSR.Toolkit.realSourcesC_intAtN6 _root_.OSR.Toolkit.realSourcesC_intAtN5 _root_.OSR.Toolkit.realSourcesC_intAtN4 _root_.OSR.Toolkit.realSourcesC_intAtN3 _root_.OSR.Toolkit.realSourcesC_intAtN2 _root_.OSR.Toolkit.realSourcesC_intAtN1 _root_.OSR.Toolkit.realSourcesC_cos_one_pos
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.realSourcesC_sin_one_pos,_root_.OSR.Toolkit.realSourcesC_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

noncomputable def env_rubi_1_1_2_3_r29 (s : String) : ℝ := if s = "b" then 1 else if s = "c" then 1 else 0

/-- counterexample: over ℝ, at x=1 with a=0, b=1, c=1, d=0, other parameters 0. The source conditions hold and the integrand is defined near x=1. A residual integrand is undefined (Lean theorem OSR.SourceChecks.rubi_1_1_2_3_r29_refuted_real). -/
theorem rule12_source_counterexample_real : ¬ rule12_source.Holds .real := by
  apply not_antiderivSubstHolds_integrand env_rubi_1_1_2_3_r29 1
  · source_norm rule12_source env_rubi_1_1_2_3_r29
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source rule12_source env_rubi_1_1_2_3_r29
  · refine ⟨rule12_source.integrals[0]!, by simp [rule12_source], ?_⟩
    source_norm rule12_source env_rubi_1_1_2_3_r29
    all_goals norm_num [show rule12_source.x = "x" from rfl, Function.update, env_rubi_1_1_2_3_r29]

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.2.3 #33 fails over `ℝ` at `a = 0`, `p = -3`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule17_fractional_counterexample_real : ¬rule17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule17 h (by simp [rule17, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -3 else if s = "q" then 1 / 2 else 1)
    (by real_defined [rule17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule17, h0, h0.ne', pow_pos h0 2])
  real_defined [rule17] at hΦ

/-- 1.1.2.3 #24 fails over `ℝ` at `a = 0` and `c = 0`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule7_fractional_counterexample_real : ¬rule7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule7 h (by simp [rule7, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "p" then -3 else 1)
    (by real_defined [rule7])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule7, h0, h0.ne', pow_pos h0 2])
  real_defined [rule7] at hΦ

/-- 1.1.2.3 #30 fails over `ℝ` at `a = 0`, `p = -2`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule13_fractional_counterexample_real : ¬rule13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule13 h (by simp [rule13, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else if s = "q" then 1 / 2 else 1)
    (by real_defined [rule13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule13, h0, h0.ne', pow_pos h0 2])
  real_defined [rule13] at hΦ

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

/-- `rubi1123r33` with the condition `a ≠ 0`. -/
def rule17_nondegenerate : CRule :=
  { rule17 with
    id := rule17.id ++ "_nondegenerate"
    conditions := rule17.conditions ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.3 #33: raising `p` by 1. -/
theorem rubi1123r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body
        rule17_nondegenerate.result
      rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, rule17, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1, -, hn2, hn3⟩ := hcs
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
  grind

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real
  :=
  rubi1123r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF
  .complex :=
  rubi1123r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1123r24` with the condition `a ≠ 0`. -/
def rule7_nondegenerate : CRule :=
  { rule7 with
    id := rule7.id ++ "_nondegenerate"
    conditions := rule7.conditions ++ [.ne (.var "a") (.int 0)] }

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
  rubi1123r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_1.section1StatedVariantProofsA_real_ord

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF
  .complex :=
  rubi1123r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_1.section1StatedVariantProofsA_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi1123r30` with the condition `a ≠ 0`. -/
def rule13_nondegenerate : CRule :=
  { rule13 with
    id := rule13.id ++ "_nondegenerate"
    conditions := rule13.conditions ++ [.ne (.var "a") (.int 0)] }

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

theorem real_product (e1 e2 f1 f2 y r : ℝ)
    (h1 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e1)
    (h2 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e2) (_ : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.real.powDefined (e1 + f1 * y) r) (d2 : PowerExt.real.powDefined (e2 + f2 * y) r)
      :
    PowerExt.real.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.real.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.real.pow (e1 + f1 * y) r * PowerExt.real.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.real.ne_zero _ _ d1
  have n2 := PowerCalc.real.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.real.pow_int, mul_zpow, and_true]
    exact PowerCalc.real.int_defined _ k (mul_ne_zero n1 n2)
  · have p1 := d1.resolve_right fun h => hr h.2
    have p2 := d2.resolve_right fun h => hr h.2
    exact ⟨Or.inl (mul_pos p1 p2), Real.mul_rpow p1.le p2.le⟩

theorem complex_product (e1 e2 f1 f2 y r : ℂ)
    (h1 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e1)
    (h2 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e2)
    (h : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.complex.powDefined (e1 + f1 * y) r)
    (d2 : PowerExt.complex.powDefined (e2 + f2 * y) r) :
    PowerExt.complex.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.complex.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.complex.pow (e1 + f1 * y) r * PowerExt.complex.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.complex.ne_zero _ _ d1
  have n2 := PowerCalc.complex.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.complex.pow_int, mul_zpow, and_true]
    exact PowerCalc.complex.int_defined _ k (mul_ne_zero n1 n2)
  have nr : ¬∃ k, Interp.complex.toInt? r = some k := fun ⟨k, hk⟩ =>
    hr ⟨k, (Interp.complex.toInt?_eq _ _).1 hk⟩
  have p1 := d1.resolve_right fun h => hr h.2
  have p2 := d2.resolve_right fun h => hr h.2
  obtain ⟨-, i1, q1⟩ := h1.resolve_left nr
  obtain ⟨-, i2, q2⟩ := h2.resolve_left nr
  simp only [Complex.zero_re] at q1 q2
  generalize hz : e1 + f1 * y = z at *
  generalize hw : e2 + f2 * y = w at *
  -- A positive combination of the two factors is a positive real, so their arguments have
  -- opposite signs and add up without wrapping around.
  have hs : e2 * z + e1 * w = 2 * e1 * e2 := by rw [← hz, ← hw]; linear_combination y * h
  have him : e2.re * z.im + e1.re * w.im = 0 := by
    simpa [i1, i2] using congrArg Complex.im hs
  have a1 := Complex.mem_slitPlane_iff_arg.1 p1
  have a2 := Complex.mem_slitPlane_iff_arg.1 p2
  have hsum : z.arg + w.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
    have b1 := Complex.neg_pi_lt_arg z
    have b2 := Complex.neg_pi_lt_arg w
    have c1 := lt_of_le_of_ne (Complex.arg_le_pi z) a1.1
    have c2 := lt_of_le_of_ne (Complex.arg_le_pi w) a2.1
    rcases le_or_gt 0 z.im with hzi | hzi
    · have hwi : w.im ≤ 0 := by nlinarith [mul_nonneg q2.le hzi]
      have := Complex.arg_nonneg_iff.2 hzi
      rcases hwi.lt_or_eq with hwi | hwi
      · have := Complex.arg_neg_iff.2 hwi
        constructor <;> linarith
      · have hw0 : w.arg = 0 := by
          rw [Complex.arg_eq_zero_iff]
          exact ⟨((Complex.mem_slitPlane_iff.1 p2).resolve_right (by simp [hwi])).le, hwi⟩
        constructor <;> linarith
    · have hwi : 0 ≤ w.im := by nlinarith [mul_neg_of_pos_of_neg q2 hzi]
      have := Complex.arg_neg_iff.2 hzi
      have := Complex.arg_nonneg_iff.2 hwi
      constructor <;> linarith
  have hmem : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hsum.1, hsum.2.le⟩
  refine ⟨Or.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero n1 n2⟩), ?_⟩
  · rw [Complex.arg_mul n1 n2 hmem]
    exact hsum.2.ne
  · simp only [PowerExt.complex]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero n1 n2), Complex.cpow_def_of_ne_zero n1,
      Complex.cpow_def_of_ne_zero n2, Complex.log_mul n1 n2 hmem, ← Complex.exp_add]
    ring_nf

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
  r1123c5_holdsF Interp.real PowerExt.real PowerCalc.real real_product

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  r1123c5_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_product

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
  refine (((((hasDerivAt_id' t).mul (Toolkit.section1_1_2_Even_hasDerivAt_even K hA.self_of_nhds)).mul
    (Toolkit.section1_1_2_Even_hasDerivAt_even K hC.self_of_nhds)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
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
  exact pair_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_1_2.complex_signs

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
  refine (((((hasDerivAt_id' t).const_mul d).mul (Toolkit.section1_1_2_Even_hasDerivAt_even K hFi.self_of_nhds)).mul_const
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
    exact ⟨⟨Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _,
      S1_1_2.real_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _⟩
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
    exact ⟨⟨Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _,
      S1_1_2.complex_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _⟩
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
    exact ⟨⟨Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _,
      S1_1_2.real_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _⟩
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
    exact ⟨⟨Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _,
      S1_1_2.complex_square_pos.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [Toolkit.r1123c18, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  exact S1_1_2.neg_one_neg hG

end

end OSR.Rubi.S1_1_2_3
