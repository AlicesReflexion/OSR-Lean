module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2.Lemmas
public import OSR.Rubi.C1.S1_1_2_1.Stated
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_2_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Lp52AlgebraBounds
public import OSR.Toolkit.Lp54QuadraticBounds
public import OSR.Toolkit.Lp54QuadraticRules
public import OSR.Toolkit.Lp55QuadraticRules
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1StatedLinear
public import OSR.Toolkit.Section1_1_2_Even
public import OSR.Toolkit.Statements.IntegrationRecovered
public import OSR.Toolkit.Syntax.Lp52AlgebraBounds

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_1

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1121c2_real_empty (env : String → ℝ) (_gs : ∀ c ∈ rule2.conditions, c.Holds Interp.real env) (z : ℝ) :
    ¬Defined Interp.real (Function.update env "x" z) rule2.body := by
  projectNum [rule2,Defined,eval,Interp.real,Cond.Holds,Toolkit.lp52AlgebraBounds_realNeg,Toolkit.lp52AlgebraBounds_realZero,Toolkit.lp52AlgebraBounds_realOne,Toolkit.lp52AlgebraBounds_realTwo,Toolkit.lp52AlgebraBounds_realThree,Toolkit.lp52AlgebraBounds_realFour,Toolkit.lp52AlgebraBounds_threeHalves]

theorem rule2_real : rule2.Holds .real := by
  intro env gs t src
  exact (r1121c2_real_empty env gs t src.self_of_nhds).elim

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem halfRaise_empty (env : String → ℝ)
    (gs : ∀ g∈rule3.conditions, g.Holds .real env) (v : ℝ) :
    ¬Defined Interp.real (Function.update env "x" v) rule3.body := by
  intro src
  obtain ⟨_,_,j,hj,_⟩ := src
  have po : env "p" = (j:ℝ) := (intValue?_eq ..).1 hj
  obtain ⟨_,k,hk⟩ := gs rule3.conditions[0] (by exact List.getElem_mem ..)
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.lp54QuadraticBounds_iv (-1)
  have h := (intValue?_eq ..).1 hk
  projectNum [rule3,eval,Interp.real,neg,po] at h
  have ee : (2*j+3:ℤ)=2*k := by exact_mod_cast (show 2*(j:ℝ)+3=2*(k:ℝ) by linarith)
  omega

theorem rule3_real : rule3.Holds .real := by
  intro env gs t src
  exact (halfRaise_empty env gs t src.self_of_nhds).elim

/-- On every admissible source neighbourhood the printed result needs a nonzero constant term. -/
theorem necessary (env : String → ℝ) (v : ℝ) (Φ : String → ℝ → ℝ)
    (hg : Defined Interp.real (recEnv env ["I1"] Φ "x" v) Toolkit.raiseRule.result) : env "a"≠0 := by
  obtain ⟨_,_,k,hk,hn⟩ := hg.1.2
  have e := (intValue?_eq _ _).1 hk
  have ee : (-1:ℝ)=(k:ℝ) := by simpa [Toolkit.raiseRule,eval] using e
  have km : k = -1 := by exact_mod_cast ee.symm
  have nonzero := hn (by omega)
  intro ha
  apply nonzero
  simp [eval,recEnv,ha]

/-- counterexample: a=0, b=1, p=−2 gives a defined integrand near x=1 and a zero coefficient denominator in the result. -/
theorem rule9_counterexample_real : ¬ rule9.Holds .real := by
  show ¬ Toolkit.raiseRule.Holds .real
  let Φ : String → ℝ → ℝ := fun _ x => x * eval Interp.real (Function.update (Toolkit.lp54QuadraticBounds_sample 0 (-2)) "x" 1) Toolkit.raiseRule.integrals[0].2
  refine not_antiderivRecHolds_result (Toolkit.lp54QuadraticBounds_sample 0 (-2)) (1:ℝ) ?_ ?_ Φ ?_ ?_
  · projectNum [Toolkit.raiseRule,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp54QuadraticBounds_sample,intValue?_eq]
    exact Or.inl ⟨-8,by norm_num⟩
  · have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.lp54QuadraticBounds_iv 2
    have m2 : intValue? (-2:ℝ)=some (-2) := by simpa using Toolkit.lp54QuadraticBounds_iv (-2)
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [Toolkit.raiseRule,Defined,eval,Interp.real,Toolkit.lp54QuadraticBounds_sample,two,m2,hv]
  · intro i hi
    have eq : i = ("I1",Toolkit.raiseRule.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    dsimp only [Prod.fst, Prod.snd]
    change HasDerivAt (fun x : ℝ => x * _) (eval Interp.real (Function.update (Toolkit.lp54QuadraticBounds_sample 0 (-2)) "x" 1) Toolkit.raiseRule.integrals[0].2) 1
    simpa only [one_mul] using (hasDerivAt_id' (1:ℝ)).mul_const (eval Interp.real (Function.update (Toolkit.lp54QuadraticBounds_sample 0 (-2)) "x" 1) Toolkit.raiseRule.integrals[0].2)
  · intro hg
    exact necessary (Toolkit.lp54QuadraticBounds_sample 0 (-2)) 1 Φ hg (by simp [Toolkit.lp54QuadraticBounds_sample])

theorem lower_active : Toolkit.lp54QuadraticBounds_Active Toolkit.lower := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.lp54QuadraticBounds_iv 2
  refine ⟨Toolkit.lp54QuadraticBounds_sample 0 2,?_,?_,?_⟩
  · projectNum [Toolkit.lower,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp54QuadraticBounds_sample,intValue?_eq]
    exact Or.inl ⟨8,by norm_num⟩
  · filter_upwards with v
    projectNum [Toolkit.lower,Defined,eval,Interp.real,Toolkit.lp54QuadraticBounds_sample,two]
  · projectNum [Toolkit.lower,eval,Interp.real,Toolkit.lp54QuadraticBounds_sample,two]

end

section
open OSR OSR.Calculus

def rule9_nondegenerate : CRule := {Toolkit.raiseRule with
  id := Toolkit.raiseRule.id ++ "_nondegenerate"
  conditions := Toolkit.raiseRule.conditions ++ [.ne (.var "a") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem fixed_active : Toolkit.lp54QuadraticBounds_Active rule9_nondegenerate := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.lp54QuadraticBounds_iv 2
  have m2 : intValue? (-2:ℝ)=some (-2) := by simpa using Toolkit.lp54QuadraticBounds_iv (-2)
  refine ⟨Toolkit.lp54QuadraticBounds_sample 1 (-2),?_,?_,?_⟩
  · projectNum [rule9_nondegenerate,Toolkit.raiseRule,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp54QuadraticBounds_sample,intValue?_eq]
    exact Or.inl ⟨-8,by norm_num⟩
  · filter_upwards with v
    projectNum [rule9_nondegenerate,Toolkit.raiseRule,Defined,eval,Interp.real,Toolkit.lp54QuadraticBounds_sample,two,m2]
    positivity
  · projectNum [rule9_nondegenerate,Toolkit.raiseRule,eval,Interp.real,Toolkit.lp54QuadraticBounds_sample,two,m2]

end

section
open OSR OSR.Calculus Filter Topology

theorem lowerSlope (a b t : ℝ) (j : ℤ) (pos : 0<j) (F : ℝ → ℝ)
    (sl : HasDerivAt F ((a+b*t^2)^(j-1)) t) :
    HasDerivAt (fun z => z*(a+b*z^2)^j*(2*(j:ℝ)+1)⁻¹ + (2*a*(j:ℝ)*(2*(j:ℝ)+1)⁻¹)*F z)
      ((a+b*t^2)^j) t := by
  let Q := a+b*t^2
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have powD := (hasDerivAt_zpow j Q (Or.inr (by omega))).comp t quad
  have der := (((hasDerivAt_id' t).mul powD).mul_const (2*(j:ℝ)+1)⁻¹).add
    (sl.const_mul (2*a*(j:ℝ)*(2*(j:ℝ)+1)⁻¹))
  apply der.congr_deriv
  simp only [one_mul, Nat.reduceSub, pow_one, mul_one]
  have nj : (0:ℝ)<(j:ℝ) := by exact_mod_cast pos
  have den : (2*(j:ℝ)+1)≠0 := by positivity
  have prev : Q^(j-1)*Q=Q^j := by
    by_cases hz : Q=0
    · simp [hz,zero_zpow j pos.ne']
    · rw [← zpow_add_one₀ hz]; simp
  change (Q^j+t*((j:ℝ)*Q^(j-1)*(b*(2*t))))*_ + _*Q^(j-1)=Q^j
  field_simp [den]
  dsimp [Q] at prev ⊢
  linear_combination 2*(j:ℝ)*prev

theorem raiseSlope (a b t : ℝ) (j : ℤ) (neg : j < -1) (ha : a≠0) (nz : a+b*t^2≠0)
    (F : ℝ → ℝ) (sl : HasDerivAt F ((a+b*t^2)^(j+1)) t) :
    HasDerivAt (fun z => (-1*z)*(a+b*z^2)^(j+1)*(2*a*((j:ℝ)+1))⁻¹ +
      ((2*(j:ℝ)+3)*(2*a*((j:ℝ)+1))⁻¹)*F z) ((a+b*t^2)^j) t := by
  let Q := a+b*t^2
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have powD := (hasDerivAt_zpow (j+1) Q (Or.inl nz)).comp t quad
  have der := ((((hasDerivAt_id' t).const_mul (-1)).mul powD).mul_const (2*a*((j:ℝ)+1))⁻¹).add
    (sl.const_mul ((2*(j:ℝ)+3)*(2*a*((j:ℝ)+1))⁻¹))
  apply der.congr_deriv
  simp only [mul_one, Int.add_sub_cancel, Int.cast_add,Int.cast_one, Nat.reduceSub,pow_one]
  have nj : (j:ℝ)< -1 := by exact_mod_cast neg
  have den : (j:ℝ)+1 ≠0 := by linarith
  change ((-1)*Q^(j+1)+(-1*t)*(((j:ℝ)+1)*Q^j*(b*(2*t))))*_ + _*Q^(j+1)=Q^j
  rw [zpow_add_one₀ nz]
  field_simp [ha,den]
  dsimp [Q]
  ring

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl

theorem exponent (env : String → ℝ) (t : ℝ)
    (src : ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) Toolkit.lower.body) :
    ∃ j, intValue? (env "p")=some j := by
  obtain ⟨_,_,j,h,_⟩ := src.self_of_nhds
  exact ⟨j,h⟩

theorem rule5_real : rule5.Holds .real := by
  show Toolkit.lower.Holds .real
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  obtain ⟨j,hj⟩ := exponent env t source
  have pj := (intValue?_eq _ _).1 hj
  have g := gs Toolkit.lower.conditions[0] (by exact List.getElem_mem ..)
  project [Toolkit.lower,Cond.Holds,Defined,eval,Interp.real] at g
  have sign : 0<j := by rw [pj] at g;exact_mod_cast g
  have step : intValue? (env "p" + -1)=some (j-1) := (intValue?_eq _ _).2 (by rw [pj];push_cast;ring)
  have den : (2*env "p"+1)≠0 := by linarith
  have jn : ¬j-1<0 := by omega
  have j0 : ¬j<0 := by omega
  constructor
  · intro i hi
    have eq : i = ("I1", Toolkit.lower.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [Toolkit.lower,Defined,eval,Interp.real,recEnv,two,neg,hj,step,jn,j0] at hv ⊢
  · intro Φ slopes
    have sl := slopes Toolkit.lower.integrals[0] (by exact List.getElem_mem ..)
    project [Toolkit.lower,Defined,eval,Interp.real,recEnv,two,neg,hj,step] at sl
    constructor
    · filter_upwards [source] with v hv
      project [Toolkit.lower,Defined,eval,Interp.real,recEnv,two,neg,hj,step,den,j0,jn] at hv ⊢
    · have st := source.self_of_nhds
      project [Toolkit.lower,Defined,eval,Interp.real,recEnv,two,neg,hj,step,j0] at st ⊢
      have der := lowerSlope (env "a") (env "b") t j sign (Φ "I1") sl
      simpa [pj] using der

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using iv 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using iv (-1)
  obtain ⟨j,hj⟩ := exponent env t source
  have pj := (intValue?_eq _ _).1 hj
  have g := gs rule9_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule9_nondegenerate,Toolkit.raiseRule,Cond.Holds,Defined,eval,Interp.real] at g
  have sign : j < -1 := by rw [pj] at g;exact_mod_cast g
  have step : intValue? (env "p" + 1)=some (j+1) := (intValue?_eq _ _).2 (by rw [pj];push_cast;ring)
  have ag := gs rule9_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  have ha : env "a"≠0 := by simpa [eval] using ag.2.2
  have den : env "p"+1≠0 := by linarith
  have j0 : j<0 := by omega
  constructor
  · intro i hi
    have eq : i = ("I1", rule9_nondegenerate.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [rule9_nondegenerate,Toolkit.raiseRule,Defined,eval,Interp.real,recEnv,two,neg,hj,step,j0] at hv ⊢
    all_goals grind
  · intro Φ slopes
    have sl := slopes rule9_nondegenerate.integrals[0] (by exact List.getElem_mem ..)
    project [rule9_nondegenerate,Toolkit.raiseRule,Defined,eval,Interp.real,recEnv,two,neg,hj,step] at sl
    constructor
    · filter_upwards [source] with v hv
      project [rule9_nondegenerate,Toolkit.raiseRule,Defined,eval,Interp.real,recEnv,two,neg,hj,step,den,j0,ha] at hv ⊢
      all_goals grind
    · have st := source.self_of_nhds
      project [rule9_nondegenerate,Toolkit.raiseRule,Defined,eval,Interp.real,recEnv,two,neg,hj,step,j0] at st ⊢
      have der := raiseSlope (env "a") (env "b") t j sign ha st (Φ "I1") sl
      simpa [pj] using der

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 3, but the integrand of the first integral in the result is not defined where it is evaluated for x = 3 (Lean theorem rubi1131r21_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule18_counterexample_real : ¬ rule18.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule18.conditions rule18.body rule18.result rule18.integrals rule18.substs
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
  refine not_antiderivSubstHolds_integrand (fun s => if s = "b" then (3 : ℝ) else 0) (3 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule18, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (3 : ℝ) - 1/16 < 3 by norm_num) (show (3 : ℝ) < 3 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule18, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule18, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule18, Defined, eval, Interp.real, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open Calculus

/-- RUBI 1.1.2.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 19 (OSR legacy ID). -/
def rule18_source : CRule := { rule18 with
  id := "integration.source_1_1_2_1_r19"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:19"
  priority := 100184
  description := "RUBI 1.1.2.1, source rule 19 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:19"
    "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#18" "61e9c18ea248061cd83c67882f7c91a73cef912d" }

/-- counterexample: at b = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 3, but the integrand of the first integral in the result is not defined where it is evaluated for x = 3 (Lean theorem rubi1131r21_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule18_source_counterexample_real : ¬ rule18_source.Holds .real :=
  rule18_counterexample_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.1 #5: rewriting as the same integral. -/
theorem rubi1121r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions
      rule4.body rule4.result
      rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule4_fractional_real : rule4.HoldsF .real :=
  rubi1121r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  rubi1121r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.1 #25: raising `4⁻¹` by 1. -/
theorem rubi1131r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.noInt_4 I, Toolkit.noInt_5_4 I, false_or] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hn1, ho2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 2) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_of_closed_neg_one hbb
    have := (PowerAlg.combo K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).const_mul _).fun_mul ((K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2) hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_inv hbb0)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (5 * 4⁻¹) = P.pow (a + b * t ^ 2) (4⁻¹) * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 2) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  field_simp
  subst hz1
  grind

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rubi1131r25_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rubi1131r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.raiseRule _root_.OSR.Rubi.S1_1_2_2.rule2 _root_.OSR.Rubi.S1_1_2_2.rule3
  _root_.OSR.Toolkit.lp55QuadraticRules_affine _root_.OSR.Rubi.S1_1_2_5.rule10 _root_.OSR.Rubi.S1_1_2_5.rule31 _root_.OSR.Rubi.S1_1_2_5.rule32
  _root_.OSR.Rubi.S1_1_2_6.rule7 _root_.OSR.Rubi.S1_1_2_6.rule13 _root_.OSR.Rubi.S1_1_2_6.rule14
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.1 #5: lowering the exponent of `a + b x^2`. -/
theorem lower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" Toolkit.lower.conditions Toolkit.lower.body
      Toolkit.lower.result Toolkit.lower.integrals := by
  intro env hcs t hF
  simp [Toolkit.lower, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, -⟩ := hcs
  obtain ⟨-, h2, -⟩ := (signs p).1 hp
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  refine ⟨hF.mono fun x h => K.defined_add_neg_one h, fun Φ h1 => ⟨⟨hF, Or.inl h2⟩, ?_⟩⟩
  refine ((((hasDerivAt_id' t).mul (Toolkit.section1_1_2_Even_hasDerivAt_even K hF.self_of_nhds)).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one p hF0]
  generalize hs : 2 * p + 1 = s at h2 ⊢
  generalize hz : a + b * t ^ 2 = z at hF0 ⊢
  field_simp
  subst hz hs
  ring

theorem rule5_fractional_real : rule5.HoldsF .real := by
  show Toolkit.lower.HoldsF .real
  exact lower_holdsF Interp.real PowerExt.real PowerCalc.real S1_1_2.real_signs

theorem rule5_fractional_complex : rule5.HoldsF .complex := by
  show Toolkit.lower.HoldsF .complex
  exact lower_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_1_2.complex_signs

/-- 1.1.2.1 #9: raising the exponent of `a + b x^2`. -/
theorem fixed_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
      rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, -, ha⟩ := hcs
  have h2 := (signs p).2 hp
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hFi := hF.mono fun x h => K.defined_add_one h
  refine ⟨hFi, fun Φ h1 => ⟨⟨hFi, Or.inl ⟨ha, h2⟩⟩, ?_⟩⟩
  refine ((((hasDerivAt_id' t).mul (Toolkit.section1_1_2_Even_hasDerivAt_even K hFi.self_of_nhds)).mul_const _).neg.add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  field_simp
  ring

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  fixed_holdsF Interp.real PowerExt.real PowerCalc.real S1_1_2.real_signs

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  fixed_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_1_2.complex_signs

/-- 1.1.2.1 #2: at `a = 0`, `b = 1` and `x = 1` the integrand is a power of `1`, but the result
divides by `a`. -/
theorem rule2_fractional_counterexample_real :
    ¬rule2.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else 1
  have hcs : ∀ c ∈ rule2.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule2, env,
      PowerExt.real, Interp.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule2.body := by
    simp [rule2, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    refine ⟨⟨Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _,
      S1_1_2.real_square_pos.mono fun x h => Or.inr (Or.inl h)⟩,
      S1_1_2.real_square_pos.mono fun x h => Or.inr (Or.inr ⟨?_, -1, by simp⟩)⟩
    exact (Real.rpow_pos_of_pos h _).ne'
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rule2, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update] at hG
  exact S1_1_2.neg_one_neg hG.2

/-- The same constants over `ℂ`. -/
theorem rule2_fractional_counterexample_complex :
    ¬rule2.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else 1
  have hcs : ∀ c ∈ rule2.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule2, env,
      PowerExt.complex, Interp.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule2.body := by
    simp [rule2, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    refine ⟨⟨Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _,
      S1_1_2.complex_square_pos.mono fun x h => Or.inr (Or.inl h)⟩,
      S1_1_2.complex_square_pos.mono fun x h => Or.inr (Or.inr ⟨?_, -1, by simp⟩)⟩
    rintro rfl
    simp at h
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rule2, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update] at hG
  exact S1_1_2.neg_one_neg hG.2

/-- 1.1.2.1 #3: the same at `p = -5/2`. -/
theorem rule3_fractional_counterexample_real :
    ¬rule3.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "p" then -5 / 2 else 1
  have hcs : ∀ c ∈ rule3.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule3, CondF, DefinedF, evalF, env,
      PowerExt.real, Interp.real]
    rw [Real.rpow_neg_one]
    exact ⟨⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩, by norm_num⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule3.body := by
    simp [rule3, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      Function.update]
    exact ⟨Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _,
      S1_1_2.real_square_pos.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℝ → ℝ, ∀ i ∈ rule3.integrals,
      HasDerivAt (Φ i.1)
        (evalF Interp.real PowerExt.real (Function.update env "x" (1)) i.2) (1) := by
    refine ⟨fun _ v => evalF Interp.real PowerExt.real (Function.update env "x" (1))
      ((rule3.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs (1) hF).2 Φ hΦ).1.self_of_nhds
  simp [rule3, DefinedF, evalF, env,
      PowerExt.real, Interp.real,
      recEnv, Function.update] at hG
  exact S1_1_2.neg_one_neg hG

/-- The same constants over `ℂ`. -/
theorem rule3_fractional_counterexample_complex :
    ¬rule3.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "p" then -5 / 2 else 1
  have hcs : ∀ c ∈ rule3.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule3, CondF, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex]
    rw [Complex.cpow_neg_one]
    exact ⟨⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩, by norm_num, by norm_num⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule3.body := by
    simp [rule3, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      Function.update]
    exact ⟨Filter.Eventually.of_forall fun x => S1_1_2.square_defined x _,
      S1_1_2.complex_square_pos.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rule3.integrals,
      HasDerivAt (Φ i.1)
        (evalF Interp.complex PowerExt.complex (Function.update env "x" (1)) i.2) (1) := by
    refine ⟨fun _ v => evalF Interp.complex PowerExt.complex (Function.update env "x" (1))
      ((rule3.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs (1) hF).2 Φ hΦ).1.self_of_nhds
  simp [rule3, DefinedF, evalF, env,
      PowerExt.complex, Interp.complex,
      recEnv, Function.update] at hG
  exact S1_1_2.neg_one_neg hG

end

end OSR.Rubi.S1_1_2_1
