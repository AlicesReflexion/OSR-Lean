module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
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
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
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
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_1_2_8.Proofs2
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus

def rule112_nondegenerate : CRule := {rule112 with
  id := rule112.id ++ "_nondegenerate", conditions := [.int (.var "m"), .gt (.var "m") (.int (0))] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.release4173_1_1_2_8_r112_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem r1128c112Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" rule112_nondegenerate.conditions rule112_nondegenerate.body
      rule112_nondegenerate.result rule112_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule112_nondegenerate, rule112, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hd⟩ := hcs
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  refine ⟨⟨⟨⟨hX.mono fun v hv => K.defined_add_neg_one hv, hC.mono fun v hv => K.defined_add_one hv⟩, hA⟩,
    ⟨hX.mono fun v hv => K.defined_add_neg_one hv, hC⟩, hA⟩, fun Φ h1 h2 => ⟨Or.inl hd, ?_⟩⟩
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hCn := K.ne_zero _ _ hC.self_of_nhds
  have hi := K.mul_pow_neg_one hd
  convert (h1.const_mul (P.pow d (-1))).add ((h2.const_mul (c * P.pow d (-1))).neg) using 1
  generalize P.pow d (-1) = Di at hi ⊢
  rw [K.pow_add_one n hCn, K.pow_shift hT m (m + -1) 1 (by push_cast; ring), pow_one]
  generalize P.pow t (m + -1) = X, P.pow (c + d * t) n = Y, P.pow (a + b * P.pow t 2) p = Z
  linear_combination (-(X * t * Y * Z)) * hi

theorem rule112_nondegenerate_fractional_real : rule112_nondegenerate.HoldsF .real :=
  r1128c112Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule112_nondegenerate_fractional_complex : rule112_nondegenerate.HoldsF .complex :=
  r1128c112Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem constantSlope_holds (C : Calc I) : rule112_constant.HoldsIn I := by
  show AntiderivRecHolds I "x" rule112_constant.conditions rule112_constant.body rule112_constant.result rule112_constant.integrals
  refine antiderivRec_lin1 C _ (Toolkit.Statements.evenBinomial_weight (.var "m")) (.pow (.var "c") (.var "n")) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.eq (.var "d") (.int 0)) (by simp [rule112_constant])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rule112_constant, Toolkit.Statements.evenPower, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rule112_constant, Toolkit.Statements.evenPower, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rule112_constant, Toolkit.Statements.evenPower, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rule112_constant, Toolkit.Statements.evenPower, Toolkit.Statements.linearParts_affine, Defined, eval, hm, hn, hp, hd, two] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule112_constant, Toolkit.Statements.linearParts_affine, Toolkit.Statements.evenBinomial_weight, Toolkit.Statements.evenPower, Defined, Ok, eval, Expr.varList, hm, hn, hp, hd, two]
  all_goals grind -ring

theorem rule112_constant_real : rule112_constant.Holds .real :=
  constantSlope_holds Calc.real

theorem rule112_constant_complex : rule112_constant.Holds .complex :=
  constantSlope_holds Calc.complex

end

section
open OSR OSR.Calculus

def rule106_nondegenerate : CRule := {rule106 with
  id := rule106.id ++ "_nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0), .ne (.var "d") (.int 0)]}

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

theorem r1128c112Nondeg_proof   : AntiderivRecHolds Interp.real "x" rule112_nondegenerate.conditions rule112_nondegenerate.body rule112_nondegenerate.result rule112_nondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "d" ≠ 0 := by
    have tmp := guards (rule112_nondegenerate.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [rule112_nondegenerate,rule112,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rule112_nondegenerate,rule112,Defined,eval,im,i2,i3,i4,Interp.real,hm] at hs
  have vm := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [rule112_nondegenerate,rule112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn] at hs
  have vn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rule112_nondegenerate,rule112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp] at hs
  have vp := (intValue?_eq _ _).1 hp
  have sm : intValue? (env "m"+(-1:ℝ))=some (jm+(-1:ℤ)) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have sn : intValue? (env "n"+(1:ℝ))=some (jn+(1:ℤ)) := (intValue?_eq _ _).2 (by rw [vn];push_cast;ring)
  have pos : 0 < env "m" := by
    have tmp := guards (rule112_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule112_nondegenerate,rule112,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have positive : 0<jm := by exact_mod_cast (show (0:ℝ)<jm by rwa [←vm])
  constructor
  · intro j mem
    esimp [rule112_nondegenerate,rule112,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule112_nondegenerate,rule112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rule112_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule112_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule112_nondegenerate,rule112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule112_nondegenerate,rule112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn,recEnv,nz]
    · have h := (h1.const_mul (((1:ℝ)*((env "d")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "c")*((env "d")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule112_nondegenerate,rule112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn] at hs
      convert h using 1
      · funext z
        esimp [rule112_nondegenerate,rule112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn,recEnv]
      · esimp [rule112_nondegenerate,rule112,Defined,eval,im,i2,i3,i4,Interp.real,hm,hn,hp,sm,sn]
        have dom : jn < 0 → env "c"+env "d"*t ≠ 0 := by tauto
        rw [Lp41ShiftedPower.next (env "c"+env "d"*t) jn dom,Toolkit.zpow_eq_zpow_add_neg_one_mul t jm positive]
        field_simp [nz]
        ring

theorem rule112_nondegenerate_real : rule112_nondegenerate.Holds .real := r1128c112Nondeg_proof

theorem r1128c106Nondeg_proof   : AntiderivRecHolds Interp.real "x" rule106_nondegenerate.conditions rule106_nondegenerate.body rule106_nondegenerate.result rule106_nondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rule106_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule106_nondegenerate,rule106,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have nz2 : env "d" ≠ 0 := by
    have tmp := guards (rule106_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule106_nondegenerate,rule106,Cond.Holds,Defined,eval,i2,im,Interp.real] from tmp
  have positiveRoot : ∀ᶠ z in 𝓝 t, 0<env "e"*z := by
    have d : ∀ᶠ z in 𝓝 t, 0≤env "e"*z := by
      filter_upwards [source] with z h
      esimp [rule106_nondegenerate,rule106,Defined,eval,im,i2,i3,i4,Interp.real] at h
      tauto
    have ht : 0<env "e"*t := by
      by_contra! h
      have zero := le_antisymm h d.self_of_nhds
      have tt : t=0 := (mul_eq_zero.mp zero).resolve_left nz
      subst t
      rcases lt_or_gt_of_ne nz with hn|hp
      · obtain ⟨z,hz,hv⟩ := (d.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] (0:ℝ), 0≤env "e"*z ∧ 0<z).exists
        exact (not_lt.mpr hz) (mul_neg_of_neg_of_pos hn hv)
      · obtain ⟨z,hz,hv⟩ := (d.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ z in 𝓝[<] (0:ℝ), 0≤env "e"*z ∧ z<0).exists
        exact (not_lt.mpr hz) (mul_neg_of_pos_of_neg hp hv)
    exact (continuousAt_const (y := (0:ℝ))).eventually_lt (continuous_const.mul continuous_id).continuousAt ht
  constructor
  · intro j mem
    esimp [rule106_nondegenerate,rule106,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,positiveRoot] with z h zpos <;> esimp [rule106_nondegenerate,rule106,Defined,eval,im,i2,i3,i4,Interp.real] at h ⊢
    all_goals
      have hz0 : z ≠ 0 := right_ne_zero_of_mul zpos.ne'
      simp_all [Real.sqrt_eq_zero']
      exact h.2.2.2.ne'
  · intro Φ slopes
    have h1 := slopes (rule106_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule106_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule106_nondegenerate,rule106,Defined,eval,im,i2,i3,i4,Interp.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule106_nondegenerate,rule106,Defined,eval,im,i2,i3,i4,Interp.real,recEnv,nz,nz2]
    · have h := (h1.const_mul (((env "e")*((env "d")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "c")*(env "e")*((env "d")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule106_nondegenerate,rule106,Defined,eval,im,i2,i3,i4,Interp.real] at hs
      convert h using 1
      · funext z
        esimp [rule106_nondegenerate,rule106,Defined,eval,im,i2,i3,i4,Interp.real,recEnv]
      · esimp [rule106_nondegenerate,rule106,Defined,eval,im,i2,i3,i4,Interp.real]
        have ht := positiveRoot.self_of_nhds
        have hR := Real.sq_sqrt ht.le
        have hR0 := (Real.sqrt_pos.mpr ht).ne'
        obtain ⟨_,_,hb,hq⟩ := hs
        generalize varR : Real.sqrt (env "e"*t) = R at hR hR0 ⊢
        generalize varQ : Real.sqrt (env "a"+env "b"*t^2) = Q at hq ⊢
        field_simp [hR0,hq,hb,nz,nz2]
        linear_combination (env "d") * hR

theorem rule106_nondegenerate_real : rule106_nondegenerate.Holds .real := r1128c106Nondeg_proof

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem r1128c109_refute [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" rule109.conditions rule109.body rule109.result rule109.integrals := by
  let sample := fun s:String => (1:K)
  apply not_antiderivRecHolds_integrand sample (1:K) ?_ ?_ ?_
  · norm_num [rule109,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [rule109,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four] at *
    all_goals tauto
  · refine ⟨rule109.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [rule109,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule109_counterexample_real : ¬ rule109.Holds .real := r1128c109_refute _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule109_counterexample_complex : ¬ rule109.Holds .complex := r1128c109_refute _

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

/-- 1.1.2.8 #183 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule121_fractional_counterexample_real :
    ¬rule121.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule121 h (by simp [rule121, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [rule121])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule121, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule121] at hΦ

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

/-- 1.1.2.8 #169 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule107_fractional_counterexample_real :
    ¬rule107.HoldsF .real := by
  intro h
  have hΦ := Toolkit.residual_integral_defined rule107 h
    (fun s => 1)
    (by real_defined [rule107, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule107, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
  real_defined [rule107, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational]
    at hΦ

/-- 1.1.2.8 #172 fails over `ℝ` at `n = -2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule110_fractional_counterexample_real :
    ¬rule110.HoldsF .real := by
  intro h
  have hΦ := Toolkit.residual_integral_defined rule110 h
    (fun s => if s = "n" then -2 else 1)
    (by real_defined [rule110, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule110, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
  real_defined [rule110, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational]
    at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #167: rewriting as another integral. -/
theorem rubi1128r167_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule105.conditions
      rule105.body rule105.result
      rule105.integrals := by
  intro env hcs t hF
  simp [rule105, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow (c + d * t) n = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp

theorem rule105_fractional_real : rule105.HoldsF .real :=
  rubi1128r167_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule105_fractional_complex : rule105.HoldsF .complex :=
  rubi1128r167_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.8 #188: rewriting as the same integral. -/
theorem rubi1128r188_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule126.conditions
      rule126.body rule126.result
      rule126.integrals := by
  intro env _ t hF
  simp [rule126, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule126_fractional_real : rule126.HoldsF .real :=
  rubi1128r188_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule126_fractional_complex : rule126.HoldsF .complex :=
  rubi1128r188_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.linearParts_affine _root_.OSR.Toolkit.Statements.evenPower
  _root_.OSR.Toolkit.Statements.evenBinomial_weight _root_.OSR.Toolkit.Statements.evenBinomial_coeff _root_.OSR.Rubi.S1_1_2_8.rule52 _root_.OSR.Rubi.S1_1_2_8.rule72
  _root_.OSR.Rubi.S1_1_2_8.rule94 _root_.OSR.Rubi.S1_1_2_8.rule106
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- A square root of `e x` that is defined near `t` is taken at `e t ≠ 0`. -/
theorem real_inner (e t : ℝ) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, Interp.real.rootDefined (e * v) 2) : e * t ≠ 0 := by
  intro h0
  obtain rfl := (mul_eq_zero.1 h0).resolve_left he
  have ht : Tendsto (fun s : ℝ => -s / e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => -s / e := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hp⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  rw [mul_div_cancel₀ _ he] at hs
  simp only [Interp.real] at hs
  linarith [hs.2, Set.mem_Ioi.1 hp]

theorem complex_inner (e t : ℂ) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, Interp.complex.rootDefined (e * v) 2) : e * t ≠ 0 := by
  intro h0
  obtain rfl := (mul_eq_zero.1 h0).resolve_left he
  have ht : Tendsto (fun s : ℝ => -(s : ℂ) / e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => -(s : ℂ) / e := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hp⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hp := Set.mem_Ioi.1 hp
  rw [mul_div_cancel₀ _ he] at hs
  simp only [Interp.complex] at hs
  rcases hs.2 with hs | hs
  · rw [Complex.mem_slitPlane_iff] at hs
    simp at hs
    linarith
  · simp at hs
    exact hp.ne' hs

theorem real_square (u : ℝ) (hu : Interp.real.rootDefined u 2) :
    Interp.real.root u 2 ^ 2 = u := Real.sq_sqrt hu.2

theorem complex_square (u : ℂ) (_ : Interp.complex.rootDefined u 2) :
    Interp.complex.root u 2 ^ 2 = u := Complex.cpow_ofNat_inv_pow _ 2

omit [CharZero 𝕜] in
/-- Release #106: `x / (c + d x) = (1 - c / (c + d x)) / d` next to two square roots. -/
theorem r1128c106Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (square : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u)
    (inner : ∀ e t : 𝕜, e ≠ 0 → (∀ᶠ v in 𝓝 t, I.rootDefined (e * v) 2) → e * t ≠ 0) :
    AntiderivRecHoldsF I P "x" rule106_nondegenerate.conditions
      rule106_nondegenerate.body
      rule106_nondegenerate.result rule106_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule106_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hd⟩ := hcs
  obtain ⟨hR, hQ, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 ∧ I.root (a + b * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  have het := inner e t he hR
  have hr (x : 𝕜) (h : I.rootDefined (e * x) 2) (h0 : x ≠ 0) : I.root (e * x) 2 ≠ 0 :=
    fun h' => mul_ne_zero he h0 (by rw [← square _ h, h']; ring)
  have hR1 : ∀ᶠ x in 𝓝 t, I.root (e * x) 2 ≠ 0 := by
    filter_upwards [hR, eventually_ne_nhds (right_ne_zero_of_mul het)] with x h h0 using hr x h h0
  obtain ⟨hC0, hQ0⟩ := hz.self_of_nhds
  have hR0 := hR1.self_of_nhds
  have hr2 := square _ hR.self_of_nhds
  refine ⟨⟨⟨⟨hR, hQ⟩, (hR1.and hz).mono fun x h => Or.inl ⟨h.1, h.2.2⟩⟩,
    ⟨hR, hQ⟩, (hR1.and hz).mono fun x h => Or.inl ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e * d⁻¹)).add (h2.const_mul (-(c * e * d⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (e * t) 2 = R at *
  generalize I.root (a + b * t ^ 2) 2 = Q at *
  generalize hzC : c + d * t = C at hC0 ⊢
  field_simp
  rw [← hzC]
  linear_combination d * hr2

theorem rule106_nondegenerate_fractional_real : rule106_nondegenerate.HoldsF .real :=
  r1128c106Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    real_square real_inner

theorem rule106_nondegenerate_fractional_complex : rule106_nondegenerate.HoldsF .complex :=
  r1128c106Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_square complex_inner

omit [CharZero 𝕜] in
/-- Release #112 with `d = 0`: the constant factor `c^n`. -/
theorem constantSlope_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule112_constant.conditions rule112_constant.body
      rule112_constant.result rule112_constant.integrals := by
  intro env hcs t hF
  simp [rule112_constant, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨-, -, rfl⟩ := hcs
  simp only [zero_mul, add_zero] at *
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  refine ⟨⟨hX, hA⟩, fun Φ h1 => ⟨hC.self_of_nhds, ?_⟩⟩
  convert h1.const_mul (P.pow c n) using 1
  ring

theorem rule112_constant_fractional_real : rule112_constant.HoldsF .real :=
  constantSlope_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule112_constant_fractional_complex : rule112_constant.HoldsF .complex :=
  constantSlope_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_1_2_8

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_8.rule106_fractional_complex : OSR.Rubi.S1_1_2_8.rule106.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule106_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule106, OSR.Rubi.S1_1_2_8.rule106_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule106_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule106_fractional_real : OSR.Rubi.S1_1_2_8.rule106.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule106_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule106, OSR.Rubi.S1_1_2_8.rule106_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule106_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule106_real : OSR.Rubi.S1_1_2_8.rule106.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_8.rule106_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule106, OSR.Rubi.S1_1_2_8.rule106_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule106_nondegenerate_real

theorem OSR.Rubi.S1_1_2_8.rule112_fractional_complex : OSR.Rubi.S1_1_2_8.rule112.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_8.rule112_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule112, OSR.Rubi.S1_1_2_8.rule112_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule112_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_8.rule112_fractional_real : OSR.Rubi.S1_1_2_8.rule112.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_8.rule112_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule112, OSR.Rubi.S1_1_2_8.rule112_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule112_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_8.rule112_real : OSR.Rubi.S1_1_2_8.rule112.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_8.rule112_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_8.rule112, OSR.Rubi.S1_1_2_8.rule112_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_8.rule112_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule122_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule122.conditions rule122.body rule122.result rule122.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule122, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H6 (by push_cast; ring)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp1 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (c + d * x) 2
      * (c + d * x) ^ k1) k1 H6
      (by ring) (by rw [hb1])
  have hz1 : c ^ (k1 + 1) = c ^ k1
      * c := zpow_shift (n := k1) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c) (k1 + 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : (c + d * x) ^ (k1 + 1) = (c + d * x) ^ k1 * (c + d
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)) (k1 + 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  have hn2 : I.root (a + b * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination x * h)
  have hn3 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6)))
  have hn4 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (hn2) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn3⟩, ⟨⟨hr1, H7⟩, hn4⟩, ⟨hp2.1, hp3.1⟩, hn1⟩, hp2.1, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rule122_fractional_real : rule122.HoldsF .real := rule122_linear Laws.real

theorem rule122_fractional_complex : rule122.HoldsF .complex := rule122_linear Laws.complex

theorem rule123_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule123.conditions rule123.body rule123.result rule123.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule123, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H6 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz2 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := c + d * x) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((c + d * x) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  have hn2 : I.root (a + b * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination x * h)
  have hn3 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn3⟩, ⟨hp1.1, H7, hn2⟩, ⟨hp2.1, hp3.1⟩, hn1⟩, hp2.1, ?_⟩
  have hx1 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule123_fractional_real : rule123.HoldsF .real := rule123_linear Laws.real

theorem rule123_fractional_complex : rule123.HoldsF .complex := rule123_linear Laws.complex

theorem rule125_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule125.conditions rule125.body rule125.result rule125.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule125, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, ⟨k2, hi2⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : n = (k2 : 𝕜) - 1 / 2 := by linear_combination hi2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k2 H9 (by ring)
  have hz1 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d
      * x)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d * x)⁻¹ := hz1
  have hp2 := L.half_pow (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k2 * (c + d * x)⁻¹)) (k2 - 1) H9
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : (a + b * x ^ 2) ^ (k1 - 1) = (a + b * x ^ 2) ^ k1 * (a + b
      * x ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (a + b * x ^ 2) ^ (k1 - 1) = (a + b * x ^ 2) ^ k1 * (a + b * x ^ 2)⁻¹ := hz2
  have hp3 := L.half_pow (v := a + b * x ^ 2) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b
      * x ^ 2) 2 * ((a + b * x ^ 2) ^ k1 * (a + b * x ^ 2)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb2])
  have hp4 := L.int_pow (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨hp3.1, hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H9))⟩, hp1.1, hp4.1⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k3 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k2 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  generalize (a + b * x ^ 2) ^ k1 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule125_fractional_real : rule125.HoldsF .real := rule125_linear Laws.real

theorem rule125_fractional_complex : rule125.HoldsF .complex := rule125_linear Laws.complex

theorem rule114_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule114.conditions rule114.body rule114.result rule114.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule114, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H6 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz1
  have hp1 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H6
      (by push_cast; ring) (by rw [hb1])
  have hz2 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c⁻¹) (k1 - 1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2]
  have hr2 : a + b * x ^ 2 ≠ 0 := L.radicand_pow (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4 H5
  have hn1 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) ((L.root_ne H7 hr2))) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6)))
  have hn2 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hr2)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn1⟩, ⟨⟨hr1, H7⟩, hn2⟩, ⟨⟨hp2.1, hp3.1⟩, hp3.1⟩, H8⟩, hp2.1, ?_⟩
  have hx1 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx2 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx3 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hr2)
  have hx4 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule114_fractional_real : rule114.HoldsF .real := rule114_linear NearLaws.real

theorem rule114_fractional_complex : rule114.HoldsF .complex := rule114_linear NearLaws.complex

theorem rule115_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule115.conditions rule115.body rule115.result rule115.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule115, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H6 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz2 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := c + d * x) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((c + d * x) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hr2 : a + b * x ^ 2 ≠ 0 := L.radicand_pow (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4 H5
  have hn1 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) ((L.root_ne H7 hr2))) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn1⟩, ⟨hp1.1, H7, (L.root_ne H7 hr2)⟩, ⟨hp2.1, hp3.1⟩, H8⟩, hp2.1, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx3 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hr2)
  have hx4 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule115_fractional_real : rule115.HoldsF .real := rule115_linear NearLaws.real

theorem rule115_fractional_complex : rule115.HoldsF .complex := rule115_linear NearLaws.complex

theorem rule120_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule120.conditions rule120.body rule120.result rule120.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule120, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨⟨ha0, hb⟩, ha, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h0⟩ := hF
  have h3 : I.lt 0 (-1 * b * a⁻¹) := by
    rw [show -1 * b * a⁻¹ = -(b * a⁻¹) by ring]
    exact L.lt_neg _ hb
  have h4 := (L.root_of_pos _ h3).1
  have h5 := L.root_sq _ h4
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  have h6 : a + b * x ^ 2 = a * ((1 + -1 * r * x) * (1 + r * x)) := by
    have h7 : a * r ^ 2 = -b := by rw [h5]; field_simp
    linear_combination x ^ 2 * h7
  rw [h6] at h2 h0 ⊢
  obtain ⟨h9, h10⟩ := L.root_scale _ _ ha h2
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.root_conj (1 + -1 * r * x) (1 + r * x) 1 1 h11 h11 (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  have h15 := L.root_of_pos a ha
  have h16 := L.root_ne h15.1 h15.2
  rw [h10, h12.2 h9] at h0 ⊢
  have h17 : x * I.root (c + d * x) 2 * I.root (1 + -1 * r * x) 2 * I.root (1 + r * x) 2 ≠ 0 :=
    fun h => h0 (by linear_combination I.root a 2 * h)
  exact ⟨⟨⟨⟨h1, ⟨ha0, h4⟩, h13⟩, ⟨ha0, h4⟩, h14⟩, h17⟩, ⟨h15.1, h16⟩, by
    rw [one_mul, one_mul, one_mul, ← mul_inv]; exact congrArg _ (by ring)⟩

theorem rule120_fractional_real : rule120.HoldsF .real := rule120_linear NearLaws.real

theorem rule120_fractional_complex : rule120.HoldsF .complex := rule120_linear NearLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule116_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule116.conditions rule116.body rule116.result rule116.integrals :=
        by
  refine L.reduction_near (derivative% rule116) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule116, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, Ho1, ⟨k2, hi2⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H8 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz1
  have hp1 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz2 : c ^ (k1 - 2) = c ^ k1
      * (c ^ 2)⁻¹ := zpow_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜) - 3 / 2 + -1 * 1 * 2⁻¹) (r := c ^ k1
      * (c ^ 2)⁻¹) (k1 - 2) (H2)
      (by push_cast; ring) (hz2)
  have hp3 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k2 : 𝕜) / 2)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.int_pow (v := c) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)
  have hn2 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn1
          (by linear_combination 1 * h)
  have hn3 : a + b * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H9 hn3)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H8)))
  have hn5 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hn7 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn8 : e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show e * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn7)
  have hn9 : 2 * e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * e * ((k2 : 𝕜) / 2 + 1) = e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (H1) (hn7)
  refine ⟨⟨⟨hp3.1, ⟨hr1, H9⟩, hn4⟩, ⟨⟨⟨⟨⟨hp5.1, hp2.1⟩, hp5.1⟩, hp2.1⟩, hp6.1⟩, hp6.1⟩, hn5⟩,
      ⟨⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hr1⟩, H9⟩, hn8⟩, hn9⟩, fun _ => (L.pow.ne_zero _ _ H8), fun _ => hn3⟩,
      ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hn3)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn10 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn7)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize P.pow (e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize I.root (a + b * x ^ 2) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X5 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(b * x ^ 2) + X5 ^ 2) + b * x ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule116_fractional_real : rule116.HoldsF .real := rule116_reduction Laws.real .real .real

theorem rule116_fractional_complex : rule116.HoldsF .complex :=
    rule116_reduction Laws.complex .complex .complex

theorem rule124_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule124.conditions rule124.body rule124.result rule124.integrals :=
        by
  refine L.reduction (derivative% rule124) rfl (by decide) fun env hc x hF => ?_
  simp only [rule124, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, Ho1, ⟨k2, hi2⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H8 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz1
  have hp1 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz2 : c ^ (k1 - 2) = c ^ k1
      * (c ^ 2)⁻¹ := zpow_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜) - 3 / 2 + -1 * 1 * 2⁻¹) (r := c ^ k1
      * (c ^ 2)⁻¹) (k1 - 2) (H2)
      (by push_cast; ring) (hz2)
  have hp3 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k2 : 𝕜) / 2)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.int_pow (v := c) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (H10) ((L.root_ne hr1 (L.pow.ne_zero _ _ H8)))
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hn4 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : a * e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a * e * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * a * e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H1)) (hn4)
  have hn6 : 2 * a * e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * a * e * ((k2 : 𝕜) / 2 + 1) = a * e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (H5) (H1)) (hn4)
  have hn7 := L.of_root_ne H9 H10
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨hp3.1, ⟨hr1, H9⟩, hn1⟩, ⟨⟨⟨⟨hp5.1, hp2.1⟩, hp5.1⟩, hp2.1⟩, hp6.1⟩, hn2⟩, ⟨⟨⟨⟨⟨⟨hp2.1,
      hp3.1⟩, hr1⟩, H9⟩, hn5⟩, hn6⟩, fun _ => (L.pow.ne_zero _ _ H8), fun _ => hn8⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn9 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn4)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize P.pow (e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize I.root (a + b * x ^ 2) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X5 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(b * x ^ 2) + X5 ^ 2) + b * x ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) / 2 + 1 = D3 at *
  generalize eD4 : -(b * x ^ 2) + X5 ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule124_fractional_real : rule124.HoldsF .real := rule124_reduction Laws.real .real

theorem rule124_fractional_complex : rule124.HoldsF .complex :=
    rule124_reduction Laws.complex .complex

end

end OSR.Rubi.S1_1_2_8
