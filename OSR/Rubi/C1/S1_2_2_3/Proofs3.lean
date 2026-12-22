module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_2_5.Proofs2
public import OSR.Rubi.C1.S1_2_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus

def rule62_nondegenerate : CRule := {rule62 with
  id := rule62.id ++ "_nondegenerate", conditions := rule62.conditions ++ [.or (.ne (.var "a") (.int 0)) (.gt (.int 0) (.var "b"))]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem r1223c62Nondeg_proof  : AntiderivRecHolds Interp.real "x" rule62_nondegenerate.conditions rule62_nondegenerate.body rule62_nondegenerate.result rule62_nondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel : env "c"*env "d"^2 + -(env "a"*env "e"^2) = 0 := by
    have tmp := guards (rule62_nondegenerate.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [rule62_nondegenerate,rule62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have delta : env "c"*env "d"^2 + -(env "b"*env "d"*env "e") + env "a"*env "e"^2≠0 := by
    have tmp := guards (rule62_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule62_nondegenerate,rule62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have disc : env "b"^2 + -4*env "a"*env "c" ≠0 := by
    have tmp := guards (rule62_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule62_nondegenerate,rule62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have protect : env "a"≠0 ∨ env "b"<0 := by
    have tmp := guards (rule62_nondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rule62_nondegenerate,rule62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have srcNonneg : ∀ᶠ z in 𝓝 t, 0 ≤ env "a"+env "b"*z^2+env "c"*z^4 := by
    filter_upwards [source] with z h
    esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real] at h
    tauto
  have strict : ∀ᶠ z in 𝓝 t, env "e"≠0 ∧ 0 < env "a"+env "b"*z^2+env "c"*z^4 := by
    filter_upwards [eventually_eventually_nhds.2 srcNonneg] with z hz
    exact Lp46AlgebraKernels.quartic62_domain rel delta disc protect hz
  have nz := strict.self_of_nhds.1
  constructor
  · intro j mem
    esimp [rule62_nondegenerate,rule62,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,strict] with z h hp <;> esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real] at h ⊢
    all_goals
      have rootNZ := (Real.sqrt_pos.mpr hp.2).ne'
      grind
  · intro Φ slopes
    have h1 := slopes (rule62_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule62_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real,recEnv,nz]
    · have h := (h1.const_mul (((-1:ℝ)*(env "c")*(((env "e")^2)⁻¹)))).add (h2.const_mul ((1:ℝ)))
      have hs := source.self_of_nhds
      esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real] at hs
      convert h using 1
      · funext z
        esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real,recEnv]
      · esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real]
        have hR := Real.sq_sqrt strict.self_of_nhds.2.le
        have rn := (Real.sqrt_pos.mpr strict.self_of_nhds.2).ne'
        have bn : env "d"+env "e"*t^2≠0 := by grind
        generalize eR : Real.sqrt (env "a"+env "b"*t^2+env "c"*t^4) = R at hR rn ⊢
        generalize eB : env "d"+env "e"*t^2 = B at bn ⊢
        field_simp [nz,rn,bn]
        subst B
        linear_combination (env "e")^2*hR + rel

theorem rule62_nondegenerate_real : rule62_nondegenerate.Holds .real := r1223c62Nondeg_proof

theorem r1223c63_proof  : AntiderivRecHolds Interp.real "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel : env "c"*env "d"^2 + -(env "a"*env "e"^2) = 0 := by
    have tmp := guards (rule63.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule63,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have delta : env "c"*env "d"^2 + env "a"*env "e"^2≠0 := by
    have tmp := guards (rule63.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule63,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have srcNonneg : ∀ᶠ z in 𝓝 t, 0 ≤ env "a"+env "c"*z^4 := by
    filter_upwards [source] with z h
    esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real] at h
    tauto
  have strict : ∀ᶠ z in 𝓝 t, env "e"≠0 ∧ 0 < env "a"+env "c"*z^4 := by
    filter_upwards [srcNonneg] with z hz
    exact Lp46AlgebraKernels.quartic63_domain rel delta hz
  have nz := strict.self_of_nhds.1
  constructor
  · intro j mem
    esimp [rule63,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,strict] with z h hp <;> esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real] at h ⊢
    all_goals
      have rootNZ := (Real.sqrt_pos.mpr hp.2).ne'
      grind
  · intro Φ slopes
    have h1 := slopes (rule63.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule63.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real,recEnv,nz]
    · have h := (h1.const_mul (((-1:ℝ)*(env "c")*(((env "e")^2)⁻¹)))).add (h2.const_mul (((2:ℝ)*(env "a"))))
      have hs := source.self_of_nhds
      esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real] at hs
      convert h using 1
      · funext z
        esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real,recEnv]
      · esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real]
        have hR := Real.sq_sqrt strict.self_of_nhds.2.le
        have rn := (Real.sqrt_pos.mpr strict.self_of_nhds.2).ne'
        have bn : env "d"+env "e"*t^2≠0 := by grind
        generalize eR : Real.sqrt (env "a"+env "c"*t^4) = R at hR rn ⊢
        generalize eB : env "d"+env "e"*t^2 = B at bn ⊢
        field_simp [nz,rn,bn]
        subst B
        linear_combination (env "e")^2*hR + rel

theorem rule63_real : rule63.Holds .real := r1223c63_proof

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1223c62_failure  : ¬ AntiderivRecHolds Interp.real "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  let sample := fun s:String => if s="a" ∨ s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (0:ℝ) ?_ ?_ ?_
  · projectNum [rule62,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards with z
    projectNum [rule62,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · refine ⟨rule62.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [rule62,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero']

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule62_counterexample_real : ¬rule62.Holds .real := r1223c62_failure

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 350000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rule77_source_real : rule77_source.Holds .real := by
  apply Toolkit.pointwise rule77_source.body (rule77_source.integrals[0]!).2 (rule77_source.integrals[1]!).2 (Toolkit.firstCoeff rule77_source.result) (Toolkit.secondCoeff rule77_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule77_source.conditions[0]! ∈ rule77_source.conditions by simp [rule77_source])
  have g1 := guards _ (show rule77_source.conditions[1]! ∈ rule77_source.conditions by simp [rule77_source])
  have g2 := guards _ (show rule77_source.conditions[2]! ∈ rule77_source.conditions by simp [rule77_source])
  normalise [rule77_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g1
    rw [hz] at g2 ⊢
    linear_combination -g2
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact hd
  · generalize root_eq : √(env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,hq,hr]
    rw [← sum_eq]
    ring

theorem rule78_source_real : rule78_source.Holds .real := by
  apply Toolkit.pointwise rule78_source.body (rule78_source.integrals[0]!).2 (rule78_source.integrals[1]!).2 (Toolkit.firstCoeff rule78_source.result) (Toolkit.secondCoeff rule78_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule78_source.conditions[0]! ∈ rule78_source.conditions by simp [rule78_source])
  have g1 := guards _ (show rule78_source.conditions[1]! ∈ rule78_source.conditions by simp [rule78_source])
  normalise [rule78_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g0
    rw [hz] at g1 ⊢
    linear_combination -g1
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact hd
  · generalize root_eq : √(env "a" + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,hq,hr]
    rw [← sum_eq]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.3 #74 fails over `ℝ` at `e = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule74_fractional_counterexample_real : ¬rule74.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule74 h (by simp [rule74, List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [rule74])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule74, h0, h0.ne', pow_pos h0 2])
  real_defined [rule74] at hΦ

/-- 1.2.2.3 #30 fails over `ℝ` at `e = 0`, `q = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule60_fractional_counterexample_real : ¬rule60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule60 h (by simp [rule60, List.lookup])
    (fun s => if s = "e" then 0 else if s = "q" then 5 else 1)
    (by real_defined [rule60])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule60, h0, h0.ne', pow_pos h0 2])
  real_defined [rule60] at hΦ

/-- 1.2.2.3 #31 fails over `ℝ` at `e = 0`, `q = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule61_fractional_counterexample_real : ¬rule61.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule61 h (by simp [rule61, List.lookup])
    (fun s => if s = "e" then 0 else if s = "q" then 4 else 1)
    (by real_defined [rule61])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule61, h0, h0.ne', pow_pos h0 2])
  real_defined [rule61] at hΦ

/-- 1.2.2.3 #73 fails over `ℝ` at `e = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule73_fractional_counterexample_real : ¬rule73.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule73 h (by simp [rule73, List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [rule73])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule73, h0, h0.ne', pow_pos h0 2])
  real_defined [rule73] at hΦ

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

/-- 1.2.2.3 #64 fails over `ℝ` at `e = 0`, `b = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule64_fractional_counterexample_real : ¬rule64.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule64 h (by simp [rule64, List.lookup])
    (fun s => if s = "e" then 0 else if s = "b" then 5 else 1)
    (by real_defined [rule64])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule64, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule64] at hΦ

/-- 1.2.2.3 #72 fails over `ℝ` at `e = 0`, `a = -1`, `b = 5`, `c = -1`, `p = 3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rule72_fractional_counterexample_real : ¬rule72.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule72 h (by simp [rule72, List.lookup])
    (fun s => if s = "e" then 0 else if s = "a" ∨ s = "c" then -1 else if s = "b" then 5 else if s =
      "p" then 3 / 2 else 1)
    (by real_defined [rule72])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule72, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule72] at hΦ

/-- 1.2.2.3 #66 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule66_fractional_counterexample_real : ¬rule66.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule66 h (by simp [rule66, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [rule66])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule66, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule66] at hΦ

/-- 1.2.2.3 #75 fails over `ℝ` at `e = 0`, `b = 5`, `c = -1`, `p = 3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rule75_fractional_counterexample_real : ¬rule75.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule75 h (by simp [rule75, List.lookup])
    (fun s => if s = "e" then 0 else if s = "b" then 5 else if s = "c" then -1 else if s = "p" then
      3 / 2 else 1)
    (by real_defined [rule75])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule75, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule75] at hΦ

/-- 1.2.2.3 #67 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule67_fractional_counterexample_real : ¬rule67.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule67 h (by simp [rule67, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [rule67])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule67, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule67] at hΦ

/-- 1.2.2.3 #68 fails over `ℝ` at `e = 0`, `a = -1`, `b = 4`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule68_fractional_counterexample_real : ¬rule68.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule68 h (by simp [rule68, List.lookup])
    (fun s => if s = "e" then 0 else if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [rule68])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule68, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule68] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #28: rewriting as the same integral. -/
theorem rubi1223r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule53.conditions
      rule53.body rule53.result
      rule53.integrals := by
  intro env hcs t hF
  simp [rule53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule53_fractional_real : rule53.HoldsF .real :=
  rubi1223r28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule53_fractional_complex : rule53.HoldsF .complex :=
  rubi1223r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #29: rewriting as the same integral. -/
theorem rubi1223r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions
      rule54.body rule54.result
      rule54.integrals := by
  intro env hcs t hF
  simp [rule54, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule54_fractional_real : rule54.HoldsF .real :=
  rubi1223r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule54_fractional_complex : rule54.HoldsF .complex :=
  rubi1223r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.3 #70: splitting into two integrals. -/
theorem r1223c70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule70.conditions
      rule70.body rule70.result
      rule70.integrals := by
  intro env hcs t hF
  simp [rule70, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule70_fractional_real : rule70.HoldsF .real :=
  r1223c70_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule70_fractional_complex : rule70.HoldsF .complex :=
  r1223c70_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.3 #71: splitting into two integrals. -/
theorem r1223c71_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule71.conditions
      rule71.body rule71.result
      rule71.integrals := by
  intro env hcs t hF
  simp [rule71, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule71_fractional_real : rule71.HoldsF .real :=
  r1223c71_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule71_fractional_complex : rule71.HoldsF .complex :=
  r1223c71_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.3 #c69 fails over `ℝ` at `a = 16`, `c = -1` and `e = 0`, with `1` for every other
  parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rule69_fractional_counterexample_real : ¬rule69.HoldsF .real := by
  intro h
  have r1 : Interp.real.root 1 2 = 1 := root_sq (by norm_num) (by norm_num)
  have r2 : Interp.real.root (1 / 16) 2 = 1 / 4 := root_sq (by norm_num) (by norm_num)
  obtain ⟨Φ, hΦ⟩ := rec_defined rule69 h
    (by simp [rule69, List.lookup])
    (fun s => if s = "a" then 16 else if s = "c" then -1 else if s = "e" then 0 else 1)
    (by simp [rule69, CondF, DefinedF, evalF, real_lt, real_pow,
      real_powDefined])
    (fun v h1 h2 => by
      obtain ⟨h0, k1, k2, k3, k4⟩ := pow_bounds h1 h2
      have h3 : 0 < 16 + -v ^ 4 := by linarith
      simp [rule69, DefinedF, evalF, Toolkit.real_pow_four, real_rootDefined, real_pow,
        h3.le, h0.ne'])
  simp [rule69, DefinedF, evalF, recEnv, real_powDefined, real_pow] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #r1223c79: the square root of the quartic is a product of two square roots. -/
theorem rule79_fractional_real : rule79.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule79.conditions
    rule79.body rule79.result
      rule79.integrals
  intro env hcs t hF
  simp [rule79, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => Toolkit.quartic_factor_signs hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

/-- 1.2.2.3 #r1223c80: the square root of the quartic is a product of two square roots. -/
theorem rule80_fractional_real : rule80.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule80.conditions
    rule80.body rule80.result
      rule80.integrals
  intro env hcs t hF
  simp [rule80, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => split_r hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

/-- 1.2.2.3 #89: the integrand is a combination of the two integrands. -/
theorem rule51_fractional_real : rule51.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule51.conditions
    rule51.body rule51.result
      rule51.integrals
  intro env hcs t hF
  simp [rule51, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨⟨ha, hl⟩, -⟩ := hcs
  have a0 : a ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id ha
  have q0 : √(-(c * a⁻¹)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  refine ⟨⟨⟨h1, h2⟩, ⟨Or.inl a0, by linarith⟩, h1, h2⟩, fun Φ i1 i2 =>
    ⟨⟨⟨Or.inl a0, by linarith⟩, Or.inl q0⟩, ?_⟩⟩
  have s0 : √(a + c * t ^ 4) ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  generalize √(-(c * a⁻¹)) = q at *
  field_simp
  ring

end

end OSR.Rubi.S1_2_2_3
