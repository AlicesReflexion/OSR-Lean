module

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
public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.BinomialPrimitive
public import OSR.Handoff.BoundsHyperbolicDeriv
public import OSR.Handoff.CalculusLogCut
public import OSR.Handoff.Final322LateAlgebra
public import OSR.Handoff.Final322Mobius
public import OSR.Handoff.FinalAlgSupport
public import OSR.Handoff.FinalInverseLocal
public import OSR.Handoff.FinalInverseSupport
public import OSR.Handoff.FinalRadicalChart
public import OSR.Handoff.FinalRadicalDouble
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.HyperbolicRepairDeriv
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.Handoff.Lp37LogBoundary
public import OSR.Handoff.Lp41HyperAngles
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp42OddWeight
public import OSR.Handoff.Lp42SquareSubstitution
public import OSR.Handoff.Lp45ElementaryPowers
public import OSR.Handoff.Lp45RepeatedQuadraticKernel
public import OSR.Handoff.Lp46AlgebraKernels
public import OSR.Handoff.Lp46ElementarySlopes
public import OSR.Handoff.Lp46LogChain
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp48AlgebraKernels
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.Handoff.Lp52LogKernel
public import OSR.Handoff.Lp52LogScale
public import OSR.Handoff.Lp52LogWeights
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.Next2Rubi676Support
public import OSR.Handoff.NextInvLocal
public import OSR.Handoff.NextInvPowers
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.NextOosSupport
public import OSR.Handoff.ReauthRealDerivatives
public import OSR.Handoff.SourceComplexWitness
public import OSR.Handoff.Trig4142Primitive
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrigComplexPrimitive
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.TrigRecThree
public import OSR.Handoff.TrinomialSupport
public import OSR.Handoff.WeightedTrinomial
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Lp45AlgebraProofs
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.EvenBinomial
public import OSR.Toolkit.Statements.LinearParts
public import OSR.Toolkit.Syntax.Lp46AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp47AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp48AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp49AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp50AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp51AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp52AlgebraBounds
public import OSR.Toolkit.Syntax.NextMiscVacuous
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus

def rule112_nondegenerate : CRule := {rule112 with
  id := rule112.id ++ "_nondegenerate", conditions := rule112.conditions ++ [.ne (.var "d") (.int 0)]}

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
  id := rule106.id ++ "_nondegenerate", conditions := rule106.conditions ++ [.ne (.var "e") (.int 0), .ne (.var "d") (.int 0)]}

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
        rw [Lp41ShiftedPower.next (env "c"+env "d"*t) jn dom,Toolkit.lp45AlgebraProofs_back1 t jm positive]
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
  · norm_num [rule109,Defined,eval,Cond.Holds,sample,S1_1_2_6.lp45AlgebraWitnesses_castN1,S1_1_2_6.lp45AlgebraWitnesses_cast0,S1_1_2_6.lp45AlgebraWitnesses_cast1,S1_1_2_6.lp45AlgebraWitnesses_cast2,S1_1_2_6.lp45AlgebraWitnesses_cast3,S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [rule109,Defined,eval,Cond.Holds,sample,S1_1_2_6.lp45AlgebraWitnesses_castN1,S1_1_2_6.lp45AlgebraWitnesses_cast0,S1_1_2_6.lp45AlgebraWitnesses_cast1,S1_1_2_6.lp45AlgebraWitnesses_cast2,S1_1_2_6.lp45AlgebraWitnesses_cast3,S1_1_2_6.lp45AlgebraWitnesses_cast4] at *
    all_goals tauto
  · refine ⟨rule109.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [rule109,Defined,eval,Cond.Holds,sample,S1_1_2_6.lp45AlgebraWitnesses_castN1,S1_1_2_6.lp45AlgebraWitnesses_cast0,S1_1_2_6.lp45AlgebraWitnesses_cast1,S1_1_2_6.lp45AlgebraWitnesses_cast2,S1_1_2_6.lp45AlgebraWitnesses_cast3,S1_1_2_6.lp45AlgebraWitnesses_cast4]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule109_counterexample_real : ¬ rule109.Holds .real := r1128c109_refute _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule109_counterexample_complex : ¬ rule109.Holds .complex := r1128c109_refute _

theorem r1128c112_refute  : ¬ AntiderivRecHolds Interp.real "x" rule112.conditions rule112.body rule112.result rule112.integrals := by
  let sample := fun s:String => if s="d" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (rule112.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (rule112.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [rule112,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_6.realNeg,S1_1_2_6.realZero,S1_1_2_6.realOne,S1_1_2_6.realTwo,S1_1_2_6.realThree,S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [rule112,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_6.realNeg,S1_1_2_6.realZero,S1_1_2_6.realOne,S1_1_2_6.realTwo,S1_1_2_6.realThree,S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *

  · intro j mem
    simp [rule112] at mem
    rcases mem with rfl|rfl
    · simpa [first,rule112] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,rule112] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [rule112,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_6.realNeg,S1_1_2_6.realZero,S1_1_2_6.realOne,S1_1_2_6.realTwo,S1_1_2_6.realThree,S1_1_2_6.realFour,Real.sqrt_eq_zero',recEnv]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule112_counterexample_real : ¬ rule112.Holds .real := r1128c112_refute

theorem r1128c106_refute  : ¬ AntiderivRecHolds Interp.real "x" (rule106.conditions ++ [.ne (.var "d") (.int 0)]) rule106.body rule106.result rule106.integrals := by
  let sample := fun s:String => if s="e" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · norm_num [rule106,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_6.realNeg,S1_1_2_6.realZero,S1_1_2_6.realOne,S1_1_2_6.realTwo,S1_1_2_6.realThree,S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [rule106,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_6.realNeg,S1_1_2_6.realZero,S1_1_2_6.realOne,S1_1_2_6.realTwo,S1_1_2_6.realThree,S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · refine ⟨rule106.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [rule106,Defined,eval,Cond.Holds,sample,Interp.real,S1_1_2_6.realNeg,S1_1_2_6.realZero,S1_1_2_6.realOne,S1_1_2_6.realTwo,S1_1_2_6.realThree,S1_1_2_6.realFour,Real.sqrt_eq_zero']

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule106_counterexample_real : ¬ rule106.Holds .real := by
  intro h
  apply r1128c106_refute
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with every metavariable 0 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but a residual integrand is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR2.r80_counterexample_real). -/
theorem rule117_counterexample_real : ¬ rule117.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule117.conditions rule117.body rule117.result rule117.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule117, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule117, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule117, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule117, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.2.8 #170 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule108_fractional_counterexample_real : ¬rule108.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule108 h (by simp [rule108, List.lookup])
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [rule108])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule108, h0, h0.ne', pow_pos h0 2])
  real_defined [rule108] at hΦ

/-- 1.1.2.8 #176 fails over `ℝ` at `a = 0` and `b = 0` and `c = 0`, `n = 1 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rule114_fractional_counterexample_real : ¬rule114.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule114 h (by simp [rule114, List.lookup])
    (fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "c" then 0 else if s = "n" then
      1 / 2 else 1)
    (by real_defined [rule114])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule114, h0, h0.ne', pow_pos h0 2])
  real_defined [rule114] at hΦ

/-- 1.1.2.8 #178 fails over `ℝ` at `b = 0` and `c = 0`, `m = -3`, `n = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rule116_fractional_counterexample_real : ¬rule116.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule116 h (by simp [rule116, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then -3 else if s = "n" then
      1 / 2 else 1)
    (by real_defined [rule116])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule116, h0, h0.ne', pow_pos h0 2])
  real_defined [rule116] at hΦ

/-- 1.1.2.8 #184 fails over `ℝ` at `a = 0` and `c = 0`, `n = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule122_fractional_counterexample_real : ¬rule122.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule122 h (by simp [rule122, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "n" then 3 / 2 else 1)
    (by real_defined [rule122])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule122, h0, h0.ne', pow_pos h0 2])
  real_defined [rule122] at hΦ

/-- 1.1.2.8 #186 fails over `ℝ` at `b = 0` and `c = 0`, `m = -3`, `n = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rule124_fractional_counterexample_real : ¬rule124.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule124 h (by simp [rule124, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then -3 else if s = "n" then
      1 / 2 else 1)
    (by real_defined [rule124])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule124, h0, h0.ne', pow_pos h0 2])
  real_defined [rule124] at hΦ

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
      real_defined [rule121, h0, h0.ne', pow_pos h0 2, S1.pow_four v]
      have hn := S1.near_facts h1 h2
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

/-- 1.1.2.8 #177 fails over `ℝ` at `c = 0`, `n = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule115_fractional_counterexample_real :
    ¬rule115.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule115 h (by simp [rule115, List.lookup])
    (fun s => if s = "c" then 0 else if s = "n" then -3 / 2 else 1)
    (by real_defined [rule115, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule115, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
  real_defined [rule115, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats] at hΦ

/-- 1.1.2.8 #185 fails over `ℝ` at `c = 0`, `n = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule123_fractional_counterexample_real :
    ¬rule123.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule123 h (by simp [rule123, List.lookup])
    (fun s => if s = "c" then 0 else if s = "n" then -3 / 2 else 1)
    (by real_defined [rule123, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule123, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
  real_defined [rule123, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats] at hΦ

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
  have hΦ := S1.section1StatedCounterexamplesG_rec_integral_defined rule107 h
    (fun s => 1)
    (by real_defined [rule107, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule107, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
  real_defined [rule107, substAtF, List.lookup, S1.section1StatedCounterexamplesG_root_one, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats]
    at hΦ

/-- 1.1.2.8 #172 fails over `ℝ` at `n = -2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule110_fractional_counterexample_real :
    ¬rule110.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesG_rec_integral_defined rule110 h
    (fun s => if s = "n" then -2 else 1)
    (by real_defined [rule110, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule110, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
  real_defined [rule110, substAtF, List.lookup, S1.section1StatedCounterexamplesG_root_one, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats]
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
