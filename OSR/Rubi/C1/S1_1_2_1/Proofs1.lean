module

public import OSR.Toolkit.WeakerConditions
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
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2.Lemmas
public import OSR.Rubi.C1.S1_1_2_1.Lemmas.ReciprocalSquare
public import OSR.Rubi.C1.S1_1_2_1.ProofsSubstitutions
public import OSR.Rubi.C1.S1_1_2_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSR.Toolkit.RealRule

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

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem lower_active : Toolkit.lp54QuadraticBounds_Active Toolkit.lower := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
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
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have m2 : intValue? (-2:ℝ)=some (-2) := by simpa using Toolkit.intValue_real_intCast (-2)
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

theorem exponent (env : String → ℝ) (t : ℝ)
    (src : ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) Toolkit.lower.body) :
    ∃ j, intValue? (env "p")=some j := by
  obtain ⟨_,_,j,h,_⟩ := src.self_of_nhds
  exact ⟨j,h⟩

theorem rule5_real : rule5.Holds .real := by
  show Toolkit.lower.Holds .real
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.intValue_real_intCast (-1)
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
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.intValue_real_intCast (-1)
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
    "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#18" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := OSR.Rubi.S1_1_2_1.rule18.conditions ++
    [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)] }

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
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env _ t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.noInt_4 I, Toolkit.noInt_5_4 I, false_or] at *
  obtain ⟨hba, hbb⟩ := hF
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
  rubi1131r25_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rubi1131r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.raiseRule
  _root_.OSR.Toolkit.lp55QuadraticRules_affine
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
  refine ((((hasDerivAt_id' t).mul (Toolkit.hasDerivAt_pow_even_quadratic K hF.self_of_nhds)).mul_const _).add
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
  exact lower_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_sign_exclusions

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
  refine ((((hasDerivAt_id' t).mul (Toolkit.hasDerivAt_pow_even_quadratic K hFi.self_of_nhds)).mul_const _).neg.add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  field_simp
  ring

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  fixed_holdsF Interp.real PowerExt.real PowerCalc.real S1_1_2.real_signs

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  fixed_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_sign_exclusions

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
    refine ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _,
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
    refine ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _,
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
    exact ⟨Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _,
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
    exact ⟨Filter.Eventually.of_forall fun x => Toolkit.square_defined_or x _,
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

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule22_fractional_real : CRule.HoldsF rule22 .real :=
  antiderivSubstHoldsF_sign (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have ha : env "a" < 0 := by simpa [CondF, evalF, DefinedF, Interp.real] using (H₀ _
      (List.mem_of_getElem? (i := 0) rfl))
    refine ⟨2 * (√(env "b" / -env "a") / env "b"), fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℝ),
      fun v hF => ?_⟩
    dsimp only [rule22] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    simp only [RealRule.rpow_quarter hF₀.1]
    obtain ⟨hU, h⟩ := hF₀
    have ha₀ := ha.ne
    have hv : v ≠ 0 := by
      rintro rfl
      norm_num at hU
      linarith
    have hb' : 0 < env "b" := by
      by_contra h
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (sq_nonneg v)]
    have hs : 0 < env "b" / -env "a" := div_pos hb' (neg_pos.2 ha)
    have e : √(-1 * env "b" * v ^ 2 * (env "a")⁻¹) = √(env "b" / -env "a") * |v| := by
      rw [show -1 * env "b" * v ^ 2 * (env "a")⁻¹ = env "b" / -env "a" * v ^ 2 by field_simp,
        Real.sqrt_mul hs.le,
        Real.sqrt_sq_eq_abs]
    have e₁ : 1 + -1 * (env "a" + env "b" * v ^ 2) * (env "a")⁻¹ = -1 * env "b" * v ^ 2 * (env
      "a")⁻¹ := by
      field_simp
      ring
    have p : 0 ≤ -1 * env "b" * v ^ 2 * (env "a")⁻¹ := by
      rw [show -1 * env "b" * v ^ 2 * (env "a")⁻¹ = env "b" / -env "a" * v ^ 2 by field_simp]
      positivity
    have s := (Real.sqrt_pos.2 hs).ne'
    have hv' := abs_ne_zero.2 hv
    have hy := Real.rpow_pos_of_pos hU 4⁻¹
    have hd := RealRule.hasStrictDerivAt_quarter (((hasStrictDerivAt_pow 2 v).const_mul (env
      "b")).const_add
      (env "a")) hU
    rw [e₁, e]
    refine ⟨hv, hU, fun E hE hx => ?_, ⟨⟨ha.ne, p⟩, mul_ne_zero s hv'⟩, _, hd, ?_, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), e]
      exact ⟨⟨⟨ha.ne, p⟩, mul_ne_zero hb hv⟩, by ring⟩
    · simp [hb, hv, hy.ne', hU.ne']
    · have h4 := RealRule.rpow_quarter hU
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
      generalize √(env "b" / -env "a") = S at *
      generalize env "a" + env "b" * v ^ 2 = U at *
      generalize U ^ (4⁻¹ : ℝ) = y at *
      subst h4
      field_simp
      norm_num
      ring

end

end OSR.Rubi.S1_1_2_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_1.rule9_fractional_complex : OSR.Rubi.S1_1_2_1.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_1.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_1.rule9, OSR.Rubi.S1_1_2_1.rule9_nondegenerate, OSR.Toolkit.raiseRule]) (by simp)
    OSR.Rubi.S1_1_2_1.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_1.rule9_fractional_real : OSR.Rubi.S1_1_2_1.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_1.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_1.rule9, OSR.Rubi.S1_1_2_1.rule9_nondegenerate, OSR.Toolkit.raiseRule]) (by simp)
    OSR.Rubi.S1_1_2_1.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_1.rule9_real : OSR.Rubi.S1_1_2_1.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_1.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_1.rule9, OSR.Rubi.S1_1_2_1.rule9_nondegenerate, OSR.Toolkit.raiseRule]) (by simp)
    OSR.Rubi.S1_1_2_1.rule9_nondegenerate_real

namespace OSR.Rubi.S1_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! ### `(a + b x²)^(-7/6)` -/

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is `3^(-7/6)`, but the residual
integrand needs the cube root of `1 - 4/3 < 0`, which is not defined over ℝ. -/
theorem rule8_fractional_counterexample_real : ¬ rule8.HoldsF .real := by
  intro h
  change AntiderivSubstHoldsF (Interp.real.withExt Ext.none) (PowerExt.realWith Ext.none) "x"
    rule8.conditions rule8.body rule8.result rule8.integrals rule8.substs at h
  let env : String → ℝ := fun s => if s = "a" then -1 else 1
  have ea : env "a" = -1 := rfl
  have eb : env "b" = 1 := rfl
  have hcs : ∀ c ∈ rule8.conditions, CondF (Interp.real.withExt Ext.none)
      (PowerExt.realWith Ext.none) env c := by
    simp [rule8, env, CondF, DefinedF, evalF]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedF (Interp.real.withExt Ext.none)
      (PowerExt.realWith Ext.none) (Function.update env "x" v) rule8.body := by
    have : ∀ᶠ v : ℝ in 𝓝 2, 0 < -1 + 1 * v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => -1 + 1 * v ^ 2) 2 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    refine this.mono fun v hv => ?_
    slope_values [rule8]
    simp only [rv_two, rv_inv, rv_inv', rv_pow_two, rv_pow_inv, rv_frac _ sevenths_real, ea, eb]
    exact ⟨⟨trivial, trivial, hv⟩, (Real.rpow_pos_of_pos hv _).ne'⟩
  have hG := ((h env hcs 2 hF).1 _ (List.mem_singleton.2 rfl)).2.self_of_nhds
  simp only [rule8, substAtF, List.lookup, beq_self_eq_true] at hG
  slope_values [rule8] at hG
  simp only [rv_two, rv_inv, rv_inv', rv_pow_two, rv_pow_inv, rv_frac _ one_third_real, ea, eb,
    rv_root_eq] at hG
  have h1 := hG.1.2.2
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)] at h1
  norm_num at h1

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is `3^(-7/6)`, but the residual
integrand needs the cube root of `1 - 4/3 < 0`, which is on the branch cut over ℂ. -/
theorem rule8_fractional_counterexample_complex : ¬ rule8.HoldsF .complex := by
  intro h
  change AntiderivSubstHoldsF (Interp.complex.withExt Ext.none) (PowerExt.complexWith Ext.none) "x"
    rule8.conditions rule8.body rule8.result rule8.integrals rule8.substs at h
  let env : String → ℂ := fun s => if s = "a" then -1 else 1
  have ea : env "a" = -1 := rfl
  have eb : env "b" = 1 := rfl
  have hcs : ∀ c ∈ rule8.conditions, CondF (Interp.complex.withExt Ext.none)
      (PowerExt.complexWith Ext.none) env c := by
    simp [rule8, env, CondF, DefinedF, evalF]
  have hF : ∀ᶠ v in 𝓝 (2 : ℂ), DefinedF (Interp.complex.withExt Ext.none)
      (PowerExt.complexWith Ext.none) (Function.update env "x" v) rule8.body := by
    have : ∀ᶠ v : ℂ in 𝓝 2, -1 + 1 * v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => -1 + 1 * v ^ 2) 2 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
    refine this.mono fun v hv => ?_
    slope_values [rule8]
    simp only [cv_two, cv_inv, cv_inv', cv_pow_two, cv_pow_inv, cv_frac _ sevenths, ea, eb]
    exact ⟨⟨trivial, trivial, hv⟩, (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2
      (Complex.slitPlane_ne_zero hv)⟩
  have hG := ((h env hcs 2 hF).1 _ (List.mem_singleton.2 rfl)).2.self_of_nhds
  simp only [rule8, substAtF, List.lookup, beq_self_eq_true] at hG
  slope_values [rule8] at hG
  simp only [cv_two, cv_inv, cv_inv', cv_pow_two, cv_pow_inv, cv_frac _ one_third, ea, eb,
    cv_root_eq] at hG
  have h1 := hG.1.2.2
  rw [mul_pow, inv_pow, show FnC.sqrt (-1 + 1 * 2 ^ 2) ^ 2 = -1 + 1 * 2 ^ 2 by simp [FnC.sqrt]] at h1
  rw [show (1 : ℂ) + -1 * 1 * (2 ^ 2 * (-1 + 1 * 2 ^ 2)⁻¹) = ((-3⁻¹ : ℝ) : ℂ) by
    push_cast; norm_num, Complex.ofReal_mem_slitPlane] at h1
  norm_num at h1

/-- `rule8` with two changes: `a` has a logarithm, so `a > 0` over ℝ, and over ℂ only points x are
taken where 1 + b x²/a is not a real number ≤ 0 (`offCutComplex`). Without them: at `a = -1`, `b = 1`,
`x = 2` the residual integrand has a power of a negative number. -/
def rule8_nondegenerate : CRule := { rule8 with
  id := rule8.id ++ "_nondegenerate"
  conditions := .defined (.app1 .ln (.var "a")) :: rule8.conditions
  offCutComplex := [cutArg] }

/-- The heads `rule8_nondegenerate` uses, with their registered meanings. -/
def rule8_nondegenerate.heads : List OSR.HeadSem := []

theorem rule8_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule8_nondegenerate.heads rule8_nondegenerate .complex := by
  refine ⟨by simp [Supported, rule8_nondegenerate.heads], fun E _ => ?_⟩
  have ha' : Cond.ne (.var "a") (.int 0) ∈ rule8_nondegenerate.conditions := by
    simp [rule8_nondegenerate, rule8]
  have hb' : Cond.ne (.var "b") (.int 0) ∈ rule8_nondegenerate.conditions := by
    simp [rule8_nondegenerate, rule8]
  refine ⟨show CutThin _ _ "x" rule8_nondegenerate.conditions rule8.body [cutArg] from
    cutThin_of_varies fun env hc t _ e he => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    have a0 := ne_of_condF hc "a" ha'
    have b0 := ne_of_condF hc "b" hb'
    refine ⟨.of_forall fun v => ?_, (varies_one_add_mul_sq_mul_inv a0 b0).congr fun v => ?_⟩
    · slope_values [cutArg]
      simp only [cv_two, cv_inv]
      exact ⟨trivial, a0⟩
    · slope_values [cutArg]
      simp only [cv_pow_two, cv_pow_inv]
  change AntiderivSubstHoldsF _ _ "x" rule8_nondegenerate.conditions
    (cutAway rule8.body [cutArg]) rule8.result rule8.integrals rule8.substs
  refine antiderivSubstHoldsF_local (by decide) fun env hc =>
    ⟨fun v => 1 * ((env "a" + env "b" * v ^ 2) ^ (2 * 3⁻¹ : ℂ) *
      (env "a" * (env "a" + env "b" * v ^ 2)⁻¹) ^ (2 * 3⁻¹ : ℂ))⁻¹,
    fun v => v * (FnC.sqrt (env "a" + env "b" * v ^ 2))⁻¹, fun t hF => ?_⟩
  have a0 := ne_of_condF hc "a" ha'
  have b0 := ne_of_condF hc "b" hb'
  have hs : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 2 ∈ Complex.slitPlane ∧
      env "a" * (env "a" + env "b" * v ^ 2)⁻¹ ∈ Complex.slitPlane := hF.mono fun v hv => by
    obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 hv
    have h2 := (h2 _ (List.mem_singleton.2 rfl)).2
    slope_values [rule8] at h1
    slope_values [cutArg] at h2
    simp only [cv_two, cv_inv, cv_inv', cv_pow_two, cv_pow_inv, cv_frac _ sevenths] at h1 h2
    refine ⟨h1.1.2.2, ?_⟩
    rw [show env "a" * (env "a" + env "b" * v ^ 2)⁻¹ = (1 + env "b" * v ^ 2 * (env "a")⁻¹)⁻¹ by
      rw [show 1 + env "b" * v ^ 2 * (env "a")⁻¹ = (env "a" + env "b" * v ^ 2) * (env "a")⁻¹ by
        field_simp, mul_inv, inv_inv, mul_comm]]
    exact inv_mem_slit h2
  constructor
  · filter_upwards [pow_mul_pow_local (q := fun v => env "a" + env "b" * v ^ 2) (2 * 3⁻¹)
      (by fun_prop) hs] with v hv
    rw [hv]
  filter_upwards [hs] with v ⟨hq, hw⟩
  rw [evalF_cutAway]
  generalize hqv : env "a" + env "b" * v ^ 2 = q at *
  have q0 := Complex.slitPlane_ne_zero hq
  have w0 := Complex.slitPlane_ne_zero hw
  have S2 : FnC.sqrt q ^ 2 = q := by simp [FnC.sqrt]
  have S0 : FnC.sqrt q ≠ 0 := fun h0 => q0 (by rw [← S2, h0]; norm_num)
  have ey : 1 + -1 * env "b" * (v * (FnC.sqrt q)⁻¹) ^ 2 = env "a" * q⁻¹ := by
    rw [mul_pow, inv_pow, S2, ← hqv]; rw [← hqv] at q0; field_simp; ring
  have hd := hasStrictDerivAt_quotient_complex (a := env "a") (b := env "b") (v := v)
    (by rwa [hqv])
  rw [hqv] at hd
  slope_values [rule8]
  simp only [cv_two, cv_inv, cv_inv', cv_pow_two, cv_pow_inv, cv_frac _ two_thirds,
    cv_frac _ one_third, cv_root, cv_root_eq, hqv, ey]
  obtain ⟨Q, W, Q0, W0, e1, e2, e3, e4, e5, e6⟩ := sixths_complex q0 w0
  have p : ∀ z m : ℂ, (PowerExt.complexWith E).pow z m = z ^ m := fun _ _ => rfl
  simp only [p, e2, e3, e5, e6]
  refine ⟨⟨⟨⟨trivial, .inl hq⟩, S0⟩, trivial⟩, fun E' hE hx => ?_, ⟨⟨trivial, trivial, hw⟩, W0⟩, _, hd,
    mul_ne_zero w0 (inv_ne_zero S0), ?_⟩
  · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hqv, e3, e5]
    simp [hq, q0, hw, Q0, W0]
  · rw [e4, e1]
    field_simp

theorem rule8_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule8_nondegenerate.heads rule8_nondegenerate .real := by
  refine ⟨by simp [Supported, rule8_nondegenerate.heads], fun E _ => ?_⟩
  change AntiderivSubstHoldsF _ _ "x" rule8_nondegenerate.conditions rule8.body rule8.result
    rule8.integrals rule8.substs
  refine antiderivSubstHoldsF_const (by decide) fun env hc =>
    ⟨1 * (env "a" ^ (2 * 3⁻¹ : ℝ))⁻¹, fun v => v * (√(env "a" + env "b" * v ^ 2))⁻¹, fun v hF => ?_⟩
  have a0 : 0 < env "a" := by
    have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp only [CondF, DefinedF, evalF, true_and] at h
    exact h
  slope_values [rule8] at hF
  simp only [rv_two, rv_inv, rv_inv', rv_pow_two, rv_pow_inv, rv_frac _ sevenths_real] at hF
  have hq := hF.1.2.2
  have hd := hasStrictDerivAt_quotient_real (a := env "a") (b := env "b") (v := v) hq
  generalize hqv : env "a" + env "b" * v ^ 2 = q at *
  have hw : 0 < env "a" * q⁻¹ := mul_pos a0 (inv_pos.2 hq)
  have S0 := (Real.sqrt_pos.2 hq).ne'
  have ey : 1 + -1 * env "b" * (v * (√q)⁻¹) ^ 2 = env "a" * q⁻¹ := by
    have q0 := hq.ne'
    rw [mul_pow, inv_pow, Real.sq_sqrt hq.le, ← hqv]; rw [← hqv] at q0; field_simp; ring
  have ea : env "a" ^ (2 * 3⁻¹ : ℝ) = q ^ (2 * 3⁻¹ : ℝ) * (env "a" * q⁻¹) ^ (2 * 3⁻¹ : ℝ) := by
    rw [← Real.mul_rpow hq.le hw.le]
    congr 1
    field_simp
  slope_values [rule8]
  simp only [rv_two, rv_inv, rv_inv', rv_pow_two, rv_pow_inv, rv_frac _ two_thirds_real,
    rv_frac _ one_third_real, rv_root, rv_root_eq, hqv, ey, ea]
  obtain ⟨Q, W, Q0, W0, e1, e2, e3, e4, e5, e6⟩ := sixths_real hq hw
  have p : ∀ z m : ℝ, (PowerExt.realWith E).pow z m = z ^ m := fun _ _ => rfl
  simp only [p, e2, e3, e5, e6]
  refine ⟨⟨⟨⟨trivial, hq.le⟩, S0⟩, trivial⟩, fun E' hE hx => ?_, ⟨⟨trivial, trivial, hw⟩, W0⟩, _, hd,
    mul_ne_zero hw.ne' (inv_ne_zero S0), ?_⟩
  · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hqv, e3, e5]
    simp [hq, hq.ne', hw, Q0, W0]
  · rw [e4, e1]
    field_simp

/-! ### `1/(a + b x²)`: `arctan` -/

theorem rule10_real : rule10.Holds .real := by
  intro env hcs t hF
  simp [rule10, Cond.Holds, Defined, eval, Interp.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨h, hab, a0, b0⟩ := hcs
  obtain ⟨ha, hb⟩ := arctan_consts_pos h.2 hab
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt hb.le
  refine ⟨by simp [ha.le, hb.le, sa.ne', sb.ne'], ?_⟩
  have hl : HasDerivAt (fun v => √b * v * (√a)⁻¹) (√b * (√a)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul √b).mul_const (√a)⁻¹
  refine (hl.arctan.const_mul ((√b)⁻¹ * (√a)⁻¹)).congr_deriv ?_
  have : 0 < a + b * t ^ 2 := by positivity
  field_simp
  rw [ea, eb]
  ring

/-- counterexample: at `a = b = 1` the result is `arctan x`, which is not continuous at `x = 2i`, on
its branch cut; the integrand `1/(1 + x²)` is defined there. -/
theorem rule10_counterexample_complex : ¬ rule10.Holds .complex := fun h => by
  refine not_continuousAt_arctan ?_
  have := (h (fun _ => 1) (by
    simp [rule10, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex]) (2 * Complex.I) ?_).2.continuousAt
  · simpa [rule10, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex, FnC.sqrt] using this
  · have : ∀ᶠ v : ℂ in 𝓝 (2 * Complex.I), 1 + v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by rw [mul_pow, Complex.I_sq]; norm_num)
    exact this.mono fun v hv => by
      simpa [rule10, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv

/-- `rule10` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of arctan, although
the integrand is differentiable there. -/
def rule10_off_cut_nondegenerate : CRule := { rule10 with
  id := rule10.id ++ "_off_cut_nondegenerate"
  offCutComplex := [cutArg] }

/-- The heads `rule10_off_cut_nondegenerate` uses, with their registered meanings. -/
def rule10_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule10_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule10_off_cut_nondegenerate.heads rule10_off_cut_nondegenerate .complex := by
  refine holdsFX_reciprocal rfl rfl rfl rfl rfl (by simp [rule10_off_cut_nondegenerate, rule10])
    (by simp [rule10_off_cut_nondegenerate, rule10]) fun E env hc a0 b0 t h => ?_
  simp only [rule10_off_cut_nondegenerate, rule10, List.forall_mem_cons, CondF] at hc
  slope_values [rule10_off_cut_nondegenerate] at hc ⊢
  slope_values [rule10] at hc ⊢
  simp only [cv_inv, cv_pow_inv, cv_root, cv_root_eq, cv_pos] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := cv_signs h0 b0 hab
  obtain ⟨ma, na, ea⟩ := pos_root ha
  obtain ⟨mb, nb, eb⟩ := pos_root hb
  generalize FnC.sqrt a = A, FnC.sqrt b = B at *
  have ea' : a = A ^ 2 := ea.symm
  have eb' : b = B ^ 2 := eb.symm
  obtain ⟨h1, h2⟩ := arctan_core (f := fun v => B * v * A⁻¹) (c := 1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

theorem rule11_real : rule11.Holds .real := by
  intro env hcs t hF
  simp [rule11, Cond.Holds, Defined, eval, Interp.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨h, hab, a0, b0⟩ := hcs
  obtain ⟨ha, hb⟩ := arctan_consts_pos (a := -a) (b := -b)
    (by simpa [inv_neg] using h.2) (by simpa using hab)
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt hb.le
  refine ⟨by simp [sa.ne', sb.ne', neg_nonneg.1 ha.le, neg_nonneg.1 hb.le], ?_⟩
  have hl : HasDerivAt (fun v => √(-b) * v * (√(-a))⁻¹) (√(-b) * (√(-a))⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul √(-b)).mul_const (√(-a))⁻¹
  refine ((hl.arctan.const_mul ((√(-b))⁻¹ * (√(-a))⁻¹)).neg).congr_deriv ?_
  have : a + b * t ^ 2 < 0 := by nlinarith [sq_nonneg t]
  have := this.ne
  field_simp
  rw [ea, eb]
  field_simp
  ring

/-- counterexample: at `a = b = -1` the result is `-arctan x`, which is not continuous at `x = 2i`,
on its branch cut; the integrand `1/(-1 - x²)` is defined there. -/
theorem rule11_counterexample_complex : ¬ rule11.Holds .complex := fun h => by
  refine not_continuousAt_arctan ?_
  have := (h (fun _ => -1) (by
    simp [rule11, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex]) (2 * Complex.I) ?_).2.continuousAt.neg
  · simpa [rule11, eval, Interp.complex, FnC.sqrt, intValue?_neg_one_complex] using this
  · have : ∀ᶠ v : ℂ in 𝓝 (2 * Complex.I), -1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by rw [mul_pow, Complex.I_sq]; norm_num)
    exact this.mono fun v hv => by
      simpa [rule11, Defined, eval, Interp.complex, intValue?_neg_one_complex,
        intValue?_two_complex] using hv

/-- `rule11` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of arctan, although
the integrand is differentiable there. -/
def rule11_off_cut_nondegenerate : CRule := { rule11 with
  id := rule11.id ++ "_off_cut_nondegenerate"
  offCutComplex := [cutArg] }

/-- The heads `rule11_off_cut_nondegenerate` uses, with their registered meanings. -/
def rule11_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule11_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule11_off_cut_nondegenerate.heads rule11_off_cut_nondegenerate .complex := by
  refine holdsFX_reciprocal rfl rfl rfl rfl rfl (by simp [rule11_off_cut_nondegenerate, rule11])
    (by simp [rule11_off_cut_nondegenerate, rule11]) fun E env hc a0 b0 t h => ?_
  simp only [rule11_off_cut_nondegenerate, rule11, List.forall_mem_cons, CondF] at hc
  slope_values [rule11_off_cut_nondegenerate] at hc ⊢
  slope_values [rule11] at hc ⊢
  simp only [cv_inv, cv_pow_inv, cv_root, cv_root_eq, cv_pos, cv_neg] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := cv_signs (a := -1 * a) (b := -1 * b)
    (by rwa [show -1 * a * (-1 * b)⁻¹ = a * b⁻¹ by field_simp]) (by simpa using b0) hab
  obtain ⟨ma, na, ea⟩ := pos_root ha
  obtain ⟨mb, nb, eb⟩ := pos_root hb
  generalize FnC.sqrt (-1 * a) = A, FnC.sqrt (-1 * b) = B at *
  have ea' : a = -A ^ 2 := by rw [ea]; ring
  have eb' : b = -B ^ 2 := by rw [eb]; ring
  obtain ⟨h1, h2⟩ := arctan_core (f := fun v => B * v * A⁻¹) (c := -1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

theorem rule12_real : rule12.Holds .real := by
  intro env hcs t hF
  simp [rule12, Cond.Holds, Defined, eval, Interp.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, a0, b0⟩ := hcs
  have sc := Real.sqrt_pos.2 h
  have ec := Real.sq_sqrt h.le
  refine ⟨by simp [sc.ne', h.le, a0, b0], ?_⟩
  have hl : HasDerivAt (fun v => v * (√(a * b⁻¹))⁻¹) (√(a * b⁻¹))⁻¹ t := by
    simpa using (hasDerivAt_id t).mul_const (√(a * b⁻¹))⁻¹
  refine (hl.arctan.const_mul (√(a * b⁻¹) * a⁻¹)).congr_deriv ?_
  generalize √(a * b⁻¹) = s at *
  have hb : b = a / s ^ 2 := by rw [ec]; field_simp
  have h2 : 0 < s ^ 2 + t ^ 2 := by positivity
  have h3 := h2.ne'
  rw [hb]
  field_simp

/-- counterexample: at `a = b = 1` the result is `arctan x`, which is not continuous at `x = 2i`, on
its branch cut; the integrand `1/(1 + x²)` is defined there. -/
theorem rule12_counterexample_complex : ¬ rule12.Holds .complex := fun h => by
  refine not_continuousAt_arctan ?_
  have := (h (fun _ => 1) (by
    simp [rule12, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex]) (2 * Complex.I) ?_).2.continuousAt
  · simpa [rule12, eval, Interp.complex, FnC.sqrt, intValue?_neg_one_complex] using this
  · have : ∀ᶠ v : ℂ in 𝓝 (2 * Complex.I), 1 + v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by rw [mul_pow, Complex.I_sq]; norm_num)
    exact this.mono fun v hv => by
      simpa [rule12, Defined, eval, Interp.complex, intValue?_neg_one_complex,
        intValue?_two_complex] using hv

/-- `rule12` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of arctan, although
the integrand is differentiable there. -/
def rule12_off_cut_nondegenerate : CRule := { rule12 with
  id := rule12.id ++ "_off_cut_nondegenerate"
  offCutComplex := [cutArg] }

/-- The heads `rule12_off_cut_nondegenerate` uses, with their registered meanings. -/
def rule12_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule12_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule12_off_cut_nondegenerate.heads rule12_off_cut_nondegenerate .complex := by
  refine holdsFX_reciprocal rfl rfl rfl rfl rfl (by simp [rule12_off_cut_nondegenerate, rule12])
    (by simp [rule12_off_cut_nondegenerate, rule12]) fun E env hc a0 b0 t h => ?_
  simp only [rule12_off_cut_nondegenerate, rule12, List.forall_mem_cons, CondF] at hc
  slope_values [rule12_off_cut_nondegenerate] at hc ⊢
  slope_values [rule12] at hc ⊢
  simp only [cv_inv, cv_pow_inv, cv_root, cv_root_eq, cv_pos] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, -⟩ := hc
  obtain ⟨mc, nc, ec⟩ := pos_root h0
  generalize FnC.sqrt (a * b⁻¹) = C at *
  obtain ⟨h1, h2⟩ := arctan_core (f := fun v => v * C⁻¹) (c := C * a⁻¹) a0
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp)
    ((hasDerivAt_id t).mul_const C⁻¹)
    (by field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨b0, .inl mc⟩, a0⟩, ⟨⟨b0, .inl mc⟩, nc⟩, hv⟩, h2⟩

/-! ### `1/(a + b x²)`: `arctanh` -/

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, which has no value over ℝ. -/
theorem rule13_counterexample_real : ¬ rule13.Holds .real := by
  refine not_antiderivHoldsUnder (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rule13, Cond.Holds, Defined, eval, Interp.real, intValue?_neg_one_real]
  · have : ∀ᶠ v : ℝ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rule13, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · simp [rule13, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, and `2` is on the branch cut of `arctanh`. -/
theorem rule13_counterexample_complex : ¬ rule13.Holds .complex := by
  refine not_antiderivHoldsUnder (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rule13, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex]
  · have : ∀ᶠ v : ℂ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rule13, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · simp [rule13, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex, FnC.sqrt, Complex.mem_slitPlane_iff]

/-- `rule13` with `½ ln|(1 + w)/(1 - w)|` for `arctanh w`. Without it: over ℝ `arctanh w` has no
value where `b x² < -a`, although the integrand has one. -/
def rule13_corrected : CRule := { rule13 with
  id := rule13.id ++ "_corrected"
  result := match rule13.result with
    | .app2 .mul c (.app1 .arctanh w) => .app2 .mul c (logRatio w)
    | e => e }

theorem rule13_corrected_real : rule13_corrected.Holds .real := by
  intro env hcs t hF
  simp [rule13_corrected, logRatio, rule13, Cond.Holds, Defined, eval, Interp.real,
    intValue?_two_real, intValue?_neg_one_real, -abs_mul, -abs_inv, -mul_inv_rev, -abs_pos, -Real.log_abs] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, hab, a0, b0⟩ := hcs
  obtain ⟨ha, hb⟩ := signs_of_neg h hab
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 (neg_pos.2 hb)
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt (neg_pos.2 hb).le
  obtain ⟨h1, h2⟩ := logRatio_core (c := (√a * √(-b))⁻¹) (f := fun v => √(-b) * v * (√a)⁻¹)
    (fun v => by field_simp; rw [ea, eb]; ring)
    (((hasDerivAt_id t).const_mul √(-b)).mul_const (√a)⁻¹)
    (by field_simp; rw [ea]) hF
  exact ⟨by simpa [sa.ne', sb.ne', ha.le, hb.le, -abs_mul, -abs_inv, -abs_pos, -Real.log_abs] using h1, h2⟩

/-- `rule13` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result has no value on the cut of arctanh, although the
integrand has one. -/
def rule13_off_cut_nondegenerate : CRule := { rule13 with
  id := rule13.id ++ "_off_cut_nondegenerate"
  offCutComplex := [cutArg] }

/-- The heads `rule13_off_cut_nondegenerate` uses, with their registered meanings. -/
def rule13_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule13_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule13_off_cut_nondegenerate.heads rule13_off_cut_nondegenerate .complex := by
  refine holdsFX_reciprocal rfl rfl rfl rfl rfl (by simp [rule13_off_cut_nondegenerate, rule13])
    (by simp [rule13_off_cut_nondegenerate, rule13]) fun E env hc a0 b0 t h => ?_
  simp only [rule13_off_cut_nondegenerate, rule13, List.forall_mem_cons, CondF] at hc
  slope_values [rule13_off_cut_nondegenerate] at hc ⊢
  slope_values [rule13] at hc ⊢
  simp only [cv_inv, cv_pow_inv, cv_root, cv_root_eq, cv_pos, cv_neg] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := cv_signs (a := a) (b := -1 * b)
    (by rwa [show a * (-1 * b)⁻¹ = -1 * (a * b⁻¹) by field_simp]) (by simpa using b0) hab
  obtain ⟨ma, na, ea⟩ := pos_root ha
  obtain ⟨mb, nb, eb⟩ := pos_root hb
  generalize FnC.sqrt a = A, FnC.sqrt (-1 * b) = B at *
  have ea' : a = A ^ 2 := ea.symm
  have eb' : b = -B ^ 2 := by rw [eb]; ring
  obtain ⟨h1, h2⟩ := arctanh_core (f := fun v => B * v * A⁻¹) (c := 1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, which has no value over ℝ. -/
theorem rule14_counterexample_real : ¬ rule14.Holds .real := by
  refine not_antiderivHoldsUnder (fun s => if s = "a" then -1 else 1) 2 ?_ ?_ ?_
  · simp [rule14, Cond.Holds, Defined, eval, Interp.real, intValue?_neg_one_real]
  · have : ∀ᶠ v : ℝ in 𝓝 2, -1 + 1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rule14, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · simp [rule14, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, and `2` is on the branch cut of `arctanh`. -/
theorem rule14_counterexample_complex : ¬ rule14.Holds .complex := by
  refine not_antiderivHoldsUnder (fun s => if s = "a" then -1 else 1) 2 ?_ ?_ ?_
  · simp [rule14, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex]
  · have : ∀ᶠ v : ℂ in 𝓝 2, -1 + 1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rule14, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · simp [rule14, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex, FnC.sqrt, Complex.mem_slitPlane_iff]

/-- `rule14` with `½ ln|(1 + w)/(1 - w)|` for `arctanh w`. Without it: over ℝ `arctanh w` has no
value where `b x² > -a`, although the integrand has one. -/
def rule14_corrected : CRule := { rule14 with
  id := rule14.id ++ "_corrected"
  result := match rule14.result with
    | .app2 .mul c (.app1 .arctanh w) => .app2 .mul c (logRatio w)
    | e => e }

theorem rule14_corrected_real : rule14_corrected.Holds .real := by
  intro env hcs t hF
  simp [rule14_corrected, logRatio, rule14, Cond.Holds, Defined, eval, Interp.real,
    intValue?_two_real, intValue?_neg_one_real, -abs_mul, -abs_inv, -mul_inv_rev, -abs_pos, -Real.log_abs] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, hab, a0, b0⟩ := hcs
  obtain ⟨hb, ha⟩ := signs_of_neg (a := b) (b := a) (by
    rw [← div_eq_mul_inv, div_neg_iff] at h ⊢; tauto) hab.symm
  have sa := Real.sqrt_pos.2 (neg_pos.2 ha)
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt (neg_pos.2 ha).le
  have eb := Real.sq_sqrt hb.le
  obtain ⟨h1, h2⟩ := logRatio_core (c := -(√(-a) * √b)⁻¹) (f := fun v => √b * v * (√(-a))⁻¹)
    (fun v => by field_simp; rw [ea, eb]; ring)
    (((hasDerivAt_id t).const_mul √b).mul_const (√(-a))⁻¹)
    (by field_simp; rw [ea]) hF
  refine ⟨by simpa [sa.ne', sb.ne', ha.le, hb.le, -abs_mul, -abs_inv, -abs_pos, -Real.log_abs] using h1, ?_⟩
  convert h2 using 2
  ring

/-- `rule14` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result has no value on the cut of arctanh, although the
integrand has one. -/
def rule14_off_cut_nondegenerate : CRule := { rule14 with
  id := rule14.id ++ "_off_cut_nondegenerate"
  offCutComplex := [cutArg] }

/-- The heads `rule14_off_cut_nondegenerate` uses, with their registered meanings. -/
def rule14_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule14_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule14_off_cut_nondegenerate.heads rule14_off_cut_nondegenerate .complex := by
  refine holdsFX_reciprocal rfl rfl rfl rfl rfl (by simp [rule14_off_cut_nondegenerate, rule14])
    (by simp [rule14_off_cut_nondegenerate, rule14]) fun E env hc a0 b0 t h => ?_
  simp only [rule14_off_cut_nondegenerate, rule14, List.forall_mem_cons, CondF] at hc
  slope_values [rule14_off_cut_nondegenerate] at hc ⊢
  slope_values [rule14] at hc ⊢
  simp only [cv_inv, cv_pow_inv, cv_root, cv_root_eq, cv_pos, cv_neg] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := cv_signs (a := -1 * a) (b := b)
    (by rwa [mul_assoc]) b0 hab
  obtain ⟨ma, na, ea⟩ := pos_root ha
  obtain ⟨mb, nb, eb⟩ := pos_root hb
  generalize FnC.sqrt (-1 * a) = A, FnC.sqrt b = B at *
  have ea' : a = -A ^ 2 := by rw [ea]; ring
  have eb' : b = B ^ 2 := eb.symm
  obtain ⟨h1, h2⟩ := arctanh_core (f := fun v => B * v * A⁻¹) (c := -1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, which has no value over ℝ. -/
theorem rule15_counterexample_real : ¬ rule15.Holds .real := by
  refine not_antiderivHoldsUnder (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rule15, Cond.Holds, Defined, eval, Interp.real, intValue?_neg_one_real]
  · have : ∀ᶠ v : ℝ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rule15, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · simp [rule15, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, and `2` is on the branch cut of `arctanh`. -/
theorem rule15_counterexample_complex : ¬ rule15.Holds .complex := by
  refine not_antiderivHoldsUnder (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rule15, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex]
  · have : ∀ᶠ v : ℂ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rule15, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · simp [rule15, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex, FnC.sqrt, Complex.mem_slitPlane_iff]

/-- `rule15` with `½ ln|(1 + w)/(1 - w)|` for `arctanh w`. Without it: over ℝ `arctanh w` has no
value where `x² > -a/b`, although the integrand has one. -/
def rule15_corrected : CRule := { rule15 with
  id := rule15.id ++ "_corrected"
  result := match rule15.result with
    | .app2 .mul c (.app1 .arctanh w) => .app2 .mul c (logRatio w)
    | e => e }

theorem rule15_corrected_real : rule15_corrected.Holds .real := by
  intro env hcs t hF
  simp [rule15_corrected, logRatio, rule15, Cond.Holds, Defined, eval, Interp.real,
    intValue?_two_real, intValue?_neg_one_real, -abs_mul, -abs_inv, -mul_inv_rev, -abs_pos, -Real.log_abs] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, a0, b0⟩ := hcs
  have h : 0 < -(a * b⁻¹) := neg_pos.2 h
  have sc := Real.sqrt_pos.2 h
  have ec := Real.sq_sqrt h.le
  obtain ⟨h1, h2⟩ := logRatio_core (b := b) (c := √(-(a * b⁻¹)) * a⁻¹) (f := fun v => v * (√(-(a * b⁻¹)))⁻¹)
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp; ring)
    ((hasDerivAt_id t).mul_const (√(-(a * b⁻¹)))⁻¹)
    (by rw [one_mul, mul_right_comm, mul_inv_cancel₀ sc.ne', one_mul]) hF
  exact ⟨by simpa [sc.ne', (neg_pos.1 h).le, a0, b0, -abs_mul, -abs_inv, -abs_pos, -Real.log_abs] using h1, h2⟩

/-- `rule15` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result has no value on the cut of arctanh, although the
integrand has one. -/
def rule15_off_cut_nondegenerate : CRule := { rule15 with
  id := rule15.id ++ "_off_cut_nondegenerate"
  offCutComplex := [cutArg] }

/-- The heads `rule15_off_cut_nondegenerate` uses, with their registered meanings. -/
def rule15_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule15_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule15_off_cut_nondegenerate.heads rule15_off_cut_nondegenerate .complex := by
  refine holdsFX_reciprocal rfl rfl rfl rfl rfl (by simp [rule15_off_cut_nondegenerate, rule15])
    (by simp [rule15_off_cut_nondegenerate, rule15]) fun E env hc a0 b0 t h => ?_
  simp only [rule15_off_cut_nondegenerate, rule15, List.forall_mem_cons, CondF] at hc
  slope_values [rule15_off_cut_nondegenerate] at hc ⊢
  slope_values [rule15] at hc ⊢
  simp only [cv_inv, cv_pow_inv, cv_root, cv_root_eq, cv_neg] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, -⟩ := hc
  rw [← mul_assoc] at h0
  obtain ⟨mc, nc, ec⟩ := pos_root h0
  generalize FnC.sqrt (-1 * a * b⁻¹) = C at *
  obtain ⟨h1, h2⟩ := arctanh_core (f := fun v => v * C⁻¹) (c := C * a⁻¹) a0
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp; ring)
    ((hasDerivAt_id t).mul_const C⁻¹)
    (by field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨b0, .inl mc⟩, a0⟩, ⟨⟨b0, .inl mc⟩, nc⟩, hv⟩, h2⟩

/-! ### `(a + b x²)^(-1/2)` -/

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule16_holds (R : EllipticRoot I P) (A : InvCalc I)
    (hD : ∀ w, I.rootDefined (1 + w ^ 2) 2 → 1 + w ^ 2 ≠ 0 → I.fnDefined .arcsinh w) :
    AntiderivHoldsUnder I "x" rule16.conditions rule16.body rule16.result := by
  intro env hcs t hF
  simp [rule16, Cond.Holds, Defined, eval, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨da, a0⟩ := R.pos _ ha
  obtain ⟨db, b0⟩ := R.pos _ hb
  have sa := R.sq _ da
  have sb := R.sq _ db
  have ra := R.root_ne da a0
  have rb := R.root_ne db b0
  have e : ∀ v, a + b * v ^ 2 = a * (1 + (I.root b 2 * v * (I.root a 2)⁻¹) ^ 2) := fun v => by
    field_simp
    rw [sa, sb]
    ring
  simp only [e] at hF ⊢
  have h : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsinh (I.root b 2 * v * (I.root a 2)⁻¹) :=
    hF.mono fun v hv => by
      obtain ⟨m1, m2⟩ := R.mul _ _ ha hv.1
      exact hD _ m1 fun h0 => hv.2 (by
        have := R.sq _ hv.1
        rw [h0, mul_zero] at this ⊢
        simpa using this)
  refine ⟨h.mono fun v hv => by tauto, ?_⟩
  have h1 := h.self_of_nhds
  have hl : HasDerivAt (fun v => I.root b 2 * v * (I.root a 2)⁻¹) (I.root b 2 * (I.root a 2)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul (I.root b 2)).mul_const (I.root a 2)⁻¹
  refine (((A.arcsinh _ h1).comp t hl).mul_const (I.root b 2)⁻¹).congr_deriv ?_
  rw [(R.mul _ _ ha hF.self_of_nhds.1).2]
  field_simp

theorem rule17_holds (R : EllipticRoot I P) (A : InvCalc I)
    (hD : ∀ w, I.rootDefined (1 - w ^ 2) 2 → 1 - w ^ 2 ≠ 0 → I.fnDefined .arcsin w) :
    AntiderivHoldsUnder I "x" rule17.conditions rule17.body rule17.result := by
  intro env hcs t hF
  simp [rule17, Cond.Holds, Defined, eval, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨da, a0⟩ := R.pos _ ha
  obtain ⟨db, b0⟩ := R.pos _ (R.neg_pos _ hb)
  have sa := R.sq _ da
  have sb := R.sq _ db
  have ra := R.root_ne da a0
  have rb := R.root_ne db b0
  have e : ∀ v, a + b * v ^ 2 = a * (1 - (I.root (-b) 2 * v * (I.root a 2)⁻¹) ^ 2) := fun v => by
    field_simp
    rw [sa, sb]
    ring
  simp only [e] at hF ⊢
  have h : ∀ᶠ v in 𝓝 t, 1 - (I.root (-b) 2 * v * (I.root a 2)⁻¹) ^ 2 ≠ 0 ∧
      I.fnDefined .arcsin (I.root (-b) 2 * v * (I.root a 2)⁻¹) :=
    hF.mono fun v hv => by
      obtain ⟨m1, m2⟩ := R.mul _ _ ha hv.1
      have n : 1 - (I.root (-b) 2 * v * (I.root a 2)⁻¹) ^ 2 ≠ 0 := fun h0 => hv.2 (by
        have := R.sq _ hv.1
        rw [h0, mul_zero] at this ⊢
        simpa using this)
      exact ⟨n, hD _ m1 n⟩
  refine ⟨h.mono fun v hv => by tauto, ?_⟩
  obtain ⟨n1, h1⟩ := h.self_of_nhds
  have hl : HasDerivAt (fun v => I.root (-b) 2 * v * (I.root a 2)⁻¹)
      (I.root (-b) 2 * (I.root a 2)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul (I.root (-b) 2)).mul_const (I.root a 2)⁻¹
  refine (((A.arcsin _ h1 n1).comp t hl).mul_const (I.root (-b) 2)⁻¹).congr_deriv ?_
  rw [(R.mul _ _ ha hF.self_of_nhds.1).2]
  field_simp

end

theorem rule16_real : rule16.Holds .real :=
  rule16_holds (EllipticRoot.real Ext.none) InvCalc.real fun _ _ _ => trivial

theorem rule16_complex : rule16.Holds .complex :=
  rule16_holds (EllipticRoot.complex Ext.none) InvCalc.complex fun w h h0 => by
    have h1 : 1 + w ^ 2 ∈ Complex.slitPlane := h.2.resolve_right h0
    rw [add_comm] at h1
    exact h1

theorem rule17_real : rule17.Holds .real :=
  rule17_holds (EllipticRoot.real Ext.none) InvCalc.real fun w h _ => by
    have h1 : 0 ≤ 1 - w ^ 2 := h.2
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))

theorem rule17_complex : rule17.Holds .complex :=
  rule17_holds (EllipticRoot.complex Ext.none) InvCalc.complex fun _ h h0 => h.2.resolve_right h0

/-- From `rule18`, which holds with fewer conditions. -/
theorem rule18_source_fractional_real : rule18_source.HoldsF .real :=
  CRule.HoldsF.real_of (r := rule18) rfl [] (by simp [rule18_source, rule18]) (by simp)
    rule18_fractional_real

/-- From `rule18`, which holds with fewer conditions. -/
theorem rule18_source_fractional_complex : rule18_source.HoldsF .complex :=
  CRule.HoldsF.complex_of (r := rule18) rfl [] (by simp [rule18_source, rule18]) (by simp)
    rule18_fractional_complex

/-! ### `(a + b x²)^(-1/4)` for `a < 0` -/

theorem rule22_fractional_complex : CRule.HoldsF rule22 .complex := by
  change AntiderivSubstHoldsF (Interp.complex.withExt Ext.none) (PowerExt.complexWith Ext.none) "x"
    rule22.conditions rule22.body rule22.result rule22.integrals rule22.substs
  refine antiderivSubstHoldsF_local (by decide) fun env hc => ?_
  have ha : ∃ r : ℝ, 0 < r ∧ env "a" = -r := by
    have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [CondF, evalF, DefinedF, Interp.complex] at h
    exact ⟨-(env "a").re, by simpa using h.2, Complex.ext (by simp) (by simpa using h.1)⟩
  have b0 : env "b" ≠ 0 := by
    have h := hc _ (List.mem_of_getElem? (i := 1) rfl)
    simpa [CondF, evalF, DefinedF, Interp.complex] using h
  obtain ⟨r, hr, ha⟩ := ha
  refine ⟨fun v => 2 * FnC.sqrt (env "b" / r * v ^ 2) * (env "b" * v)⁻¹,
    fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ), fun t hF => ?_⟩
  slope_values [rule22] at hF ⊢
  simp only [cv_two, cv_four, cv_inv, cv_inv', cv_pow_two, cv_pow_four, cv_pow_inv, cv_root,
    cv_root_eq, cv_frac _ not_int_quarter] at hF ⊢
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : ∀ v, env "b" / r * v ^ 2 = 1 + (env "a" + env "b" * v ^ 2) / r := fun v => by
    rw [ha]; field_simp; ring
  have hS : ∀ᶠ v in 𝓝 t, env "b" / r * v ^ 2 ∈ Complex.slitPlane := hF.mono fun v hv => by
    rw [e1]; exact slit_one_add hr hv.1.2.2
  constructor
  · obtain ⟨t0, h⟩ := sqrt_mul_sq_local hS.self_of_nhds
    filter_upwards [h, eventually_ne_nhds t0] with v hv v0
    rw [hv]
    field_simp
  · filter_upwards [hF, hS] with v hv hs
    have hq := hv.1.2.2
    have q0 := Complex.slitPlane_ne_zero hq
    have v0 : v ≠ 0 := by rintro rfl; simp at hs
    have s0 : FnC.sqrt (env "b" / r * v ^ 2) ≠ 0 := fun h0 => by
      have := complexSqrt_re hs
      simp [h0] at this
    have a0 : env "a" ≠ 0 := by rw [ha]; exact neg_ne_zero.2 r0
    have hY : (PowerExt.complexWith Ext.none).pow (env "a" + env "b" * v ^ 2) (1 * 4⁻¹) =
        (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ) := by rw [one_mul]; rfl
    have h4 : ((env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 4 = env "a" + env "b" * v ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    have e2 : -1 * env "b" * v ^ 2 * (env "a")⁻¹ = env "b" / r * v ^ 2 := by
      rw [ha]; field_simp
    have e3 : 1 + -1 * ((env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 4 * (env "a")⁻¹ =
        env "b" / r * v ^ 2 := by
      rw [h4, e1, ha]; field_simp
    have hd : HasStrictDerivAt (fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ)) _ v :=
      (((hasStrictDerivAt_pow 2 v).const_mul (env "b")).const_add (env "a")).cpow_const hq
    rw [Complex.cpow_sub _ _ q0, Complex.cpow_one] at hd
    have Y0 : (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ) ≠ 0 := fun h0 => q0 (by
      rw [← h4, h0]; norm_num)
    rw [e3, hY]
    refine ⟨⟨hv.1, rfl⟩, fun E hE hx => ?_, ⟨trivial, ⟨⟨trivial, a0⟩, .inl hs⟩, s0⟩, _, hd, ?_, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), e2]
      exact ⟨⟨⟨⟨trivial, a0⟩, .inl hs⟩, mul_ne_zero b0 v0⟩, rfl⟩
    · simp [b0, v0, Y0, q0]
    · generalize (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ) = Y at *
      generalize FnC.sqrt (env "b" / r * v ^ 2) = S at *
      rw [← h4]
      push_cast
      field_simp
      norm_num

end OSR.Rubi.S1_1_2_1
