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
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec
public import OSR.Toolkit.IntegrationRec16
public import OSR.Toolkit.IntegrationRec18
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.IntegrationRec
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

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_2

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.linear_linear_power` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem direct_linLinPow_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivHoldsUnderF I P "x" listRule4.conditions listRule4.body
      listRule4.result := by
  intro env hcs t hF
  simp [listRule4, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hD, hs, hm⟩ := hcs
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  obtain ⟨hF1, hF2⟩ := hF
  have hA := K.ne_zero _ _ hF1.self_of_nhds
  have hC := K.ne_zero _ _ hF2.self_of_nhds
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, hF2.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨hD, hm1⟩⟩, ?_⟩
  convert (((K.hasDerivAt_affine1 (K.defined_add_one hF1.self_of_nhds)).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hF2.self_of_nhds))).mul_const
    (P.pow ((b * c + -(a * d)) * (m + 1)) (-1))) using 1
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one m hA, K.pow_add_one n hC]
  have hi := K.mul_pow_neg_one (mul_ne_zero hD hm1)
  generalize P.pow ((b * c + -(a * d)) * (m + 1)) (-1) = Di at hi ⊢
  generalize P.pow (a + b * t) m = X, P.pow (c + d * t) n = Y
  obtain rfl : n = -m - 2 := by linear_combination hs
  linear_combination (-(X * Y)) * hi

theorem listRule4_fractional_real : listRule4.HoldsF .real :=
  direct_linLinPow_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule4_fractional_complex : listRule4.HoldsF .complex :=
  direct_linLinPow_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule31_real : rule31.Holds .real := by
  intro env guards t source
  have H := source.self_of_nhds
  simplifyExpr [rule31,substAt,Defined,eval,Interp.real,S1.i2,S1.i4,S1.im,Real.sqrt_eq_zero'] at H
  have pos : 0 < (env "b")*t := by tauto
  have sq : (Real.sqrt ((env "b")*t))^2 = (env "b")*t := Real.sq_sqrt pos.le
  have fourth : (Real.sqrt ((env "b")*t))^4 = ((env "b")*t)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq]
  have r0 := (Real.sqrt_pos.mpr pos).ne'
  have nz : (env "b")≠0 := by intro eq;rw [eq,zero_mul] at pos;exact lt_irrefl _ pos
  have residue : 0<((env "c")+((env "d")*((Real.sqrt ((env "b")*t))^2)*((env "b")⁻¹))) := by
    simplifyExpr [sq,fourth]
    field_simp [nz]
    tauto
  have cv : ContinuousAt (fun u:ℝ=>((env "c")+((env "d")*(u^2)*((env "b")⁻¹)))) (Real.sqrt ((env "b")*t)) := by fun_prop
  have nearH := cv.tendsto.eventually (eventually_gt_nhds residue)
  constructor
  · intro i mem
    simp only [rule31,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [source] with z hz
      intro g eq
      simplifyExpr [rule31] at eq
      subst g
      simplifyExpr [rule31,substAt,Defined,eval,Interp.real,S1.i2,S1.i4,S1.im,Real.sqrt_eq_zero'] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule31.substs "x" "I1" t), _
      have eq : substAt Interp.real env rule31.substs "x" "I1" t=(Real.sqrt ((env "b")*t)) := by simplifyExpr [rule31,substAt,Defined,eval,Interp.real,S1.i2,S1.i4,S1.im,Real.sqrt_eq_zero']
      rw [eq]
      filter_upwards [nearH] with u hu
      simplifyExpr [rule31,substAt,Defined,eval,Interp.real,S1.i2,S1.i4,S1.im,Real.sqrt_eq_zero']
      grind
  · intro Φ deriv
    have slope := deriv (rule31.integrals[0]) (by exact List.getElem_mem ..)
    simplifyExpr [rule31,substAt,Defined,eval,Interp.real,S1.i2,S1.i4,S1.im,Real.sqrt_eq_zero'] at slope
    have dl : HasDerivAt (fun z:ℝ=>(env "b")*z) (env "b") t := by simpa using (hasDerivAt_id t).const_mul (env "b")
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t dl
    have hh := (slope.comp t rt).const_mul (2*(env "b")⁻¹)
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule31,substAt,Defined,eval,Interp.real,S1.i2,S1.i4,S1.im,Real.sqrt_eq_zero',substEnv,nz]
    · convert hh using 1
      · funext z
        simplifyExpr [rule31,substAt,Defined,eval,Interp.real,S1.i2,S1.i4,S1.im,Real.sqrt_eq_zero',substEnv,Function.comp_def]
      · simplifyExpr [rule31,substAt,Defined,eval,Interp.real,S1.i2,S1.i4,S1.im,Real.sqrt_eq_zero',sq,fourth]
        rw [show env "d"*(env "b"*t)*(env "b")⁻¹=env "d"*t by field_simp]
        field_simp [*]

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Partial fractions of `1/((a + b x) (c + d x))`, in any interpretation. -/
theorem pfLinear_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule3.conditions listRule3.body listRule3.result
      listRule3.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.Statements.Helpers.detBC (.int 0)) (by simp [listRule3])
  simp [Cond.Holds, Defined, eval] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule3, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [listRule3, Defined, eval, Toolkit.integrationRec_toInt?_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by simp [listRule3, Defined, eval, recEnv, Toolkit.integrationRec_toInt?_neg_one, hK]
  · simp only [listRule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [listRule3, Defined, eval, Toolkit.integrationRec_toInt?_neg_one] at ht
    obtain ⟨hA, hB⟩ := ht
    have hfun : (fun w => eval I (recEnv env (listRule3.integrals.map (·.1)) Φ "x" w)
        listRule3.result) = fun w =>
          env "b" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w +
            -1 * env "d" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule3, eval, recEnv, Toolkit.integrationRec_toInt?_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [listRule3, eval, Toolkit.integrationRec_toInt?_neg_one]
    field_simp
    ring

theorem listRule3_real : listRule3.Holds .real := pfLinear_holds Interp.real

theorem listRule3_complex : listRule3.Holds .complex := pfLinear_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `((a + b x)^(m+1) (c + d x)^(n+1))' = (m + 1) (b c - a d) (a + b x)^m (c + d x)^n`
when `m + n + 2 = 0`. -/
theorem integrationRec16_linLinPow_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule4.conditions listRule4.body listRule4.result := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
    (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [listRule4])
  have hE := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0))
    (by simp [listRule4])
  have hM := hc (.ne (.var "m") (.int (-1))) (by simp [listRule4])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4, Defined, eval, hkn] at h
  have hm := Toolkit.integrationRec16_toInt?_val hkm
  have hn := Toolkit.integrationRec16_toInt?_val hkn
  have hjk : j = -k - 2 := by
    have := hE.2.2
    simp [eval, hm, hn] at this
    have h' : ((k + j + 2 : ℤ) : 𝕜) = 0 := by push_cast; linear_combination this
    have := (Int.cast_eq_zero (α := 𝕜)).1 h'
    omega
  subst hjk
  have hk1 : k ≠ -1 := by
    intro h; apply hM.2.2; simp [eval, hm, h]
  have hKv : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
    have := hK.2.2; simpa [eval] using this
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e2 : I.toInt? (-(k : 𝕜) - 2 + 1) = some (-k - 1) := T _ _ (by push_cast; ring)
  have e3 : I.toInt? (-(k : 𝕜) - 2) = some (-k - 2) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? (-1 + -(k : 𝕜)) = some (-1 - k) := T _ _ (by push_cast; ring)
  have e5 : I.toInt? (-2 - (k : 𝕜)) = some (-2 - k) := T _ _ (by push_cast; ring)
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by
    have : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show k + 1 ≠ 0 by omega)
  simp only [hm, hn] at hkm hkn
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule4.body →
      (k < 0 → env "a" + env "b" * w ≠ 0) ∧ (-k - 2 < 0 → env "c" + env "d" * w ≠ 0) := by
    intro w h
    simp [listRule4, Defined, eval, hm, hn, I.toInt?_cast, e1, e2, e3, e4, e5] at h
    exact ⟨h.1, fun hk => h.2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hA, hC⟩ := hD w hw
    simp [listRule4, Defined, eval, hm, hn, I.toInt?_cast, e1, e2, e3, e4, e5, Toolkit.integrationRec16_toInt?_m1 I, hKv,
      hm1]
    exact ⟨fun h => hA (by omega), fun h => hC (by omega)⟩
  · have hAt : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hCt : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ -k - 2 := by
      by_cases h : -k - 2 < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hfun : (fun w => eval I (Function.update env "x" w) listRule4.result) = fun w =>
        (env "a" + env "b" * w) ^ (k + 1) * (env "c" + env "d" * w) ^ (-k - 2 + 1) *
          ((env "b" * env "c" + -(env "a" * env "d")) * ((k : 𝕜) + 1))⁻¹ := by
      funext w
      simp [listRule4, eval, hm, hn, I.toInt?_cast, e1, e2, e3, e4, e5, Toolkit.integrationRec16_toInt?_m1 I]
      try ring_nf
      try simp
    rw [hfun]
    have hA' : HasDerivAt (fun w : 𝕜 => env "a" + env "b" * w) (env "b") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    have hC' : HasDerivAt (fun w : 𝕜 => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hPA := (hasDerivAt_zpow (k + 1) _ (by
      rcases hAt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega))).comp t hA'
    have hPC := (hasDerivAt_zpow (-k - 2 + 1) _ (by
      rcases hCt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega))).comp t hC'
    refine ((hPA.mul hPC).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    simp [listRule4, eval, hm, hn, I.toInt?_cast, e1, e2, e3, e4, e5]
    rw [Toolkit.integrationRec16_zpow_succ_of _ k hAt, Toolkit.integrationRec16_zpow_succ_of _ (-k - 2) hCt]
    have hDi := mul_inv_cancel₀ hKv
    have hPi := mul_inv_cancel₀ hm1
    linear_combination ((env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) ^ (-k - 2) *
        ((k : 𝕜) + 1) * ((k : 𝕜) + 1)⁻¹) * hDi +
      ((env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) ^ (-k - 2)) * hPi

theorem listRule4_real : listRule4.Holds .real := integrationRec16_linLinPow_holds Interp.real

theorem listRule4_complex : listRule4.Holds .complex := integrationRec16_linLinPow_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem linLinRecip_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule2.conditions listRule2.body listRule2.result listRule2.integrals := by
  intro env hc t hF
  have hE := (hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))
    (.int 0)) (by simp [listRule2])).2.2
  simp [eval] at hE
  have key : ∀ w : 𝕜, env "a" * env "c" + env "b" * env "d" * w ^ 2 =
      (env "a" + env "b" * w) * (env "c" + env "d" * w) := fun w => by
    linear_combination (-w) * hE
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [listRule2, Defined, eval, Toolkit.integrationRec18_toInt?_m1 I, Toolkit.integrationRec18_toInt?_2 I] at hw ⊢
    rw [key w]; simpa [not_or] using hw
  · exact Eventually.of_forall fun _ => by simp [listRule2, Defined, recEnv]
  · simp only [listRule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule2.integrals.map (·.1)) Φ "x" w)
        listRule2.result) = Φ "I1" := by
      funext w; simp [listRule2, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule2, eval, Toolkit.integrationRec18_toInt?_m1 I, Toolkit.integrationRec18_toInt?_2 I]
    rw [key t, mul_inv, mul_comm]

theorem listRule2_real : listRule2.Holds .real := linLinRecip_holds Interp.real

theorem listRule2_complex : listRule2.Holds .complex := linLinRecip_holds Interp.complex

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

/-- 1.1.1.2 #33 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule33_fractional_counterexample_real : ¬rule33.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesG_subst_integral_defined rule33 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [rule33, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule33, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
  real_defined [rule33, substAtF, List.lookup, S1.section1StatedCounterexamplesG_root_one, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats] at hΦ

/-- 1.1.1.2 #34 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule34_fractional_counterexample_real : ¬rule34.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesG_subst_integral_defined rule34 h
    (fun s => 1)
    (by real_defined [rule34, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule34, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
  real_defined [rule34, substAtF, List.lookup, S1.section1StatedCounterexamplesG_root_one, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_1_2.rule4
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem real_root (u : ℝ) (hu : Interp.real.rootDefined u 2)
    (h0 : Interp.real.root u 2 ≠ 0) : Interp.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.real.root w 2) (1 / (2 * Interp.real.root u 2)) u := by
  simp only [Interp.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

theorem complex_root (u : ℂ) (hu : Interp.complex.rootDefined u 2)
    (h0 : Interp.complex.root u 2 ≠ 0) : Interp.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.complex.root w 2) (1 / (2 * Interp.complex.root u 2)) u := by
  simp only [Interp.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, FnC.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymDeriv.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

theorem real_near (u : ℝ) (hu : Interp.real.rootDefined u 2)
  (h0 : Interp.real.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, Interp.real.rootDefined w 2 ∧ Interp.real.root w 2 ≠ 0 := by
  simp only [Interp.real] at hu h0 ⊢
  have hp : 0 < u := lt_of_le_of_ne hu.2 fun h => h0 (by simp [← h])
  filter_upwards [lt_mem_nhds hp] with w hw
  exact ⟨⟨hu.1, hw.le⟩, (Real.sqrt_pos.2 hw).ne'⟩

theorem complex_near (u : ℂ) (hu : Interp.complex.rootDefined u 2)
    (h0 : Interp.complex.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, Interp.complex.rootDefined w 2 ∧ Interp.complex.root w 2 ≠ 0 := by
  simp only [Interp.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, FnC.sqrt])
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs] with w hw
  exact ⟨⟨hu.1, Or.inl hw⟩, SymDeriv.FnC.sqrt_ne_zero hw⟩

/-- #31: the substitution `u = sqrt (b x)`. -/
theorem r1112c31_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u)
    (near : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      ∀ᶠ w in 𝓝 u, I.rootDefined w 2 ∧ I.root w 2 ≠ 0) :
    AntiderivSubstHoldsF I P "x" rule31.conditions rule31.body
      rule31.result rule31.integrals rule31.substs := by
  intro env _ t hF
  simp [rule31, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hR, hC⟩, hD⟩ := hF
  obtain ⟨hR0, hC0⟩ : I.root (b * t) 2 ≠ 0 ∧ I.root (c + d * t) 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have hb : b ≠ 0 := fun h => pow_ne_zero 2 hR0 (by rw [hr2, h, zero_mul])
  have h4 : c + d * I.root (b * t) 2 ^ 2 * b⁻¹ = c + d * t := by
    rw [hr2]
    field_simp
  have hc : ContinuousAt (fun u : 𝕜 => c + d * u ^ 2 * b⁻¹) (I.root (b * t) 2) := by fun_prop
  have hn := hc.eventually (h4.symm ▸ near _ hC.self_of_nhds hC0)
  refine ⟨⟨hR, ⟨Or.inl hb, hn.mono fun u h => h.1⟩, hn.mono fun u h => Or.inl h.2⟩,
    fun Φ hΦ => ⟨Or.inl hb, ?_⟩⟩
  have di : HasDerivAt (fun v => b * v) b t := by simpa using (hasDerivAt_id' t).const_mul b
  convert (hΦ.comp t (dr.comp t di)).const_mul (2 * b⁻¹) using 1
  · rfl
  rw [h4]
  field_simp

theorem rule31_fractional_real : rule31.HoldsF .real :=
  r1112c31_holdsF Interp.real PowerExt.real PowerCalc.real
    real_root real_near

theorem rule31_fractional_complex : rule31.HoldsF .complex :=
  r1112c31_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_root complex_near

end

end OSR.Rubi.S1_1_1_2
