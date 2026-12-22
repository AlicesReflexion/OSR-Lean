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
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.WeakerConditions
public import OSR.TrinomialPrimitive
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_4

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.release4173_1_1_2_4_r20` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem r1124c20_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body
      rule20.result rule20.integrals rule20.substs := by
  intro env hcs t hF
  simp [rule20, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, FractionalPower.substEnvF, FractionalPower.substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨-, k, hk⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  refine ⟨⟨⟨by rw [hk']; exact K.int_defined_nhds hT2 k, K.defined_affine_nhds hA0⟩,
    K.defined_affine_nhds hC0⟩, fun Φ h1 => ?_⟩
  have hsq : HasDerivAt (fun v => P.pow v 2) (2 * t) t := by
    have h : (fun v => P.pow v 2) = fun v => v ^ 2 := funext fun v => K.pow_two v
    rw [h]; simpa using hasDerivAt_pow 2 t
  convert ((h1.comp t hsq).const_mul (P.pow 2 (-1))) using 1
  · rfl
  have hk2 := hk'
  rw [K.pow_neg_one] at hk2
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk2
  rw [hk', hm, K.pow_int, K.pow_int, K.pow_neg_one, K.pow_two, zpow_add₀ hT, zpow_one, zpow_mul,
    zpow_two, pow_two]
  generalize (t * t) ^ k = Z, P.pow (a + b * P.pow t 2) p = A, P.pow (c + d * P.pow t 2) q = C
  field_simp

theorem rule20_fractional_real : rule20.HoldsF .real :=
  r1124c20_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  r1124c20_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1124c1_proof (I : Interp K) : AntiderivRecHolds I "x"
    rule1.conditions rule1.body rule1.result rule1.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rule1])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rule1,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule1,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^4)))=(env "a"+(env "b"*(z^2)))*(env "c"+(env "d"*(z^2))) := by
    linear_combination -(z^2)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rule1,Defined,eval,hm,hp,i2,i3,i4] at hz
    normalise [rule1,Defined,eval,hm,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rule1,Defined,eval,hm,hp,i2,i3,i4,factor,mul_zpow]
    ring

theorem rule1_real : rule1.Holds .real := r1124c1_proof Interp.real

theorem rule1_complex : rule1.Holds .complex := r1124c1_proof Interp.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem r1124c2_real_witness : Toolkit.Failure Interp.real rule2 :=  @Toolkit.r1124c2_failure ℝ _ _ Interp.real

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule2_counterexample_real : ¬ rule2.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c2_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds

theorem r1124c2_complex_witness : Toolkit.Failure Interp.complex rule2 :=  @Toolkit.r1124c2_failure ℂ _ _ Interp.complex

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule2_counterexample_complex : ¬ rule2.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c2_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds

theorem r1124c3_real_witness : Toolkit.Failure Interp.real rule3 :=  @Toolkit.r1124c3_failure ℝ _ _ Interp.real

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule3_counterexample_real : ¬ rule3.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c3_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds

theorem r1124c3_complex_witness : Toolkit.Failure Interp.complex rule3 :=  @Toolkit.r1124c3_failure ℂ _ _ Interp.complex

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c3_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])
set_option maxHeartbeats 1000000
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def rule2_nondegenerate : CRule := {rule2 with
  id := rule2.id++"_nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))]++[.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "b")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int 0)]}

theorem r1124c2_proof (I : Interp K) : AntiderivHoldsUnder I "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result := by
  intro env guards t source
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rule2,rule2_nondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (4*env "b"*env "d"*(env "p"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "b")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int 0)) (by simp [rule2_nondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rule2,rule2_nondegenerate])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rule2.body) : jp<0 → u0 z≠0 := by
    simplifyExpr [rule2,rule2_nondegenerate,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jp (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jp (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "c"+(env "d"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rule2.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rule2,rule2_nondegenerate,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "d"*t)) t := by
    convert (((hasDerivAt_const t (env "c":K))).add ((((hasDerivAt_const t (env "d":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jp+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rule2,rule2_nondegenerate,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := (der0).mul (der1)
    simplifyExpr [rule2,rule2_nondegenerate,Defined,eval,-mul_inv_rev,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((2*t)+(2*env "p"*t)))*((env "a"+(env "b"*(t^2)))^jp)*((env "c"+(env "d"*(t^2)))^jp)*eq0

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := r1124c2_proof Interp.real

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := r1124c2_proof Interp.complex

def rule3_nondegenerate : CRule := {rule3 with
  id := rule3.id++"_nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (5))) (.int (0))]++[.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int 0)]}

theorem r1124c3_proof (I : Interp K) : AntiderivHoldsUnder I "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rule3,rule3_nondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rule3,rule3_nondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (4*env "a"*env "c"*env "e"*(env "p"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int 0)) (by simp [rule3_nondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rule3,rule3_nondegenerate])).2.2
    simpa [eval] using H
  have eq1 : (env "m"+(4*env "p")+5)=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (5))) (.int (0))) (by simp [rule3,rule3_nondegenerate])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "e"*z)
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rule3.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rule3,rule3_nondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rule3.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rule3,rule3_nondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  let u2 (z:K) := (env "c"+(env "d"*(z^2)))
  have ok2 (z:K) (h:Defined I (Function.update env "x" z) rule3.body) : jp<0 → u2 z≠0 := by
    simplifyExpr [rule3,rule3_nondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u2]
    tauto
  have step2 := Lp41ShiftedPower.next (u2 t) jp (ok2 t source.self_of_nhds)
  have du2 : HasDerivAt u2 ((2*env "d"*t)) t := by
    convert (((hasDerivAt_const t (env "c":K))).add ((((hasDerivAt_const t (env "d":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der2 := Lp41ShiftedPower.next_deriv du2 jp (ok2 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    have dom2 (lt : jp+1<0) : u2 z≠0 := ok2 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rule3,rule3_nondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1,u2] at dom0 dom1 dom2
    tauto
  · have numDer := ((((hasDerivAt_const t ((-1):K))).mul (der0)).mul (der1)).mul (der2)
    simplifyExpr [rule3,rule3_nondegenerate,Defined,eval,-mul_inv_rev,-neg_mul,-mul_neg,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1,step2]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1,u2]
    linear_combination ((((-1)*env "a"*env "c"*env "e")+((-1)*env "b"*env "d"*env "e"*(t^4))+((-1 / 2 : K)*env "a"*env "d"*env "e"*(t^2))+((-1 / 2 : K)*env "b"*env "c"*env "e"*(t^2))))*((env "e"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*((env "c"+(env "d"*(t^2)))^jp)*eq1 + ((((-1 / 2 : K)*env "e"*(t^2))+((-1 / 2 : K)*env "e"*env "m"*(t^2))))*((env "e"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*((env "c"+(env "d"*(t^2)))^jp)*eq0

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := r1124c3_proof Interp.real

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := r1124c3_proof Interp.complex

def rule22_nondegenerate : CRule := {rule22 with
  id := rule22.id++"_nondegenerate"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0)), .ne (.var "m") (.int (-1))]++[.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int (1)))) (.int 0)]}

omit [CharZero K] in
theorem r1124c22_proof (I : Interp K) : AntiderivHoldsUnder I "x" rule22_nondegenerate.conditions rule22_nondegenerate.body rule22_nondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rule22,rule22_nondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    simplifyExpr [rule22,rule22_nondegenerate,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have ip : I.toInt? (env "p"+1)=some (jp+1) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "a"*env "e"*(env "m"+1))
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int (1)))) (.int 0)) (by simp [rule22_nondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : ((env "a"*env "d"*(env "m"+1))+((-1)*env "b"*env "c"*(env "m"+(2*env "p")+3)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))))) (.int (0))) (by simp [rule22,rule22_nondegenerate])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "e"*z)
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rule22.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rule22,rule22_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "e") t := by
    convert (((hasDerivAt_const t (env "e":K))).mul ((hasDerivAt_id' t))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "a"+(env "b"*(z^2)))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rule22.body) : jp<0 → u1 z≠0 := by
    simplifyExpr [rule22,rule22_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jp (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 ((2*env "b"*t)) t := by
    convert (((hasDerivAt_const t (env "a":K))).add ((((hasDerivAt_const t (env "b":K))).mul (((hasDerivAt_id' t)).pow 2)))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jp (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jp+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rule22,rule22_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := (((hasDerivAt_const t (env "c":K))).mul (der0)).mul (der1)
    simplifyExpr [rule22,rule22_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hp,ip,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vp]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((-1)*env "e"*(t^2)))*((env "e"*t)^jm)*((env "a"+(env "b"*(t^2)))^jp)*eq0

theorem rule22_nondegenerate_real : rule22_nondegenerate.Holds .real := r1124c22_proof Interp.real

theorem rule22_nondegenerate_complex : rule22_nondegenerate.Holds .complex := r1124c22_proof Interp.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

end

section
open OSR OSR.Calculus Filter Topology

def rule11_nondegenerate : CRule := {rule11 with
  id := rule11.id ++ "_nondegenerate", conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))] ++ [Toolkit.scaleGuard]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem valid (I : Interp K) : AntiderivSubstHolds I "x" rule11_nondegenerate.conditions rule11_nondegenerate.body rule11_nondegenerate.result rule11_nondegenerate.integrals rule11_nondegenerate.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval,substEnv]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [rule11_nondegenerate,rule11,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    have good : env "b"≠0 ∨ j=0 := by
      have g := guards Toolkit.scaleGuard (by simp [rule11_nondegenerate]); simp only [Cond.Holds,Defined,eval,true_and] at g
      rcases g with h|h
      · exact Or.inl (by simpa using h)
      · right
        have one : env "m"=1 := by simpa using h
        rw [val] at one
        have h1 : 2*j+1=1 := by exact_mod_cast one
        omega
    rcases hp : I.toInt? (env "p") with _|jp
    · have H := source.self_of_nhds
      simplifyExpr [rule11_nondegenerate,rule11,Defined,eval,hp] at H
    rcases hq : I.toInt? (env "q") with _|jq
    · have H := source.self_of_nhds
      simplifyExpr [rule11_nondegenerate,rule11,Defined,eval,hq] at H
    have plus : I.toInt? (env "p"+(env "m" + -1)*(2:K)⁻¹)=some (jp+j) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 half];push_cast;rfl)
    have H := source.self_of_nhds
    simplifyExpr [rule11_nondegenerate,rule11,Defined,eval,hm,hp,hq,i2] at H
    have avoid : 2*j+1<0 → t≠0 := by tauto
    have nearP : ∀ᶠ u in 𝓝 (t^2), jp+j<0 → env "b"*u≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>env "b"*u) (by fun_prop)
      intro hj; by_cases h : jp<0
      · simp; tauto
      · have j0 : j<0 := by omega
        exact mul_ne_zero (good.resolve_right (by omega)) (pow_ne_zero _ (avoid (by omega)))
    have nearQ : ∀ᶠ u in 𝓝 (t^2), jq<0 → env "c"+env "d"*u≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>env "c"+env "d"*u) (by fun_prop)
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearP,nearQ] with u hu hv
      simplifyExpr [rule11_nondegenerate,rule11,Defined,eval,i2,im,hp,hq,plus,half]
      simp at hu;tauto
    · rcases good with b0|rfl
      · simplifyExpr [Defined,eval,im,half,b0,zpow_ne_zero j b0]
      · simplifyExpr [Defined,eval,im,half]
    · simpa [rule11_nondegenerate,rule11,eval,i2,im,hp,hq,plus,hm,half] using Toolkit.lp42AlgebraScale_factor (env "b") t ((env "c"+env "d"*t^2)^jq) j jp good avoid

theorem rule11_nondegenerate_real : rule11_nondegenerate.Holds .real := valid _

theorem rule11_nondegenerate_complex : rule11_nondegenerate.Holds .complex := valid _

/-- The extra guard is necessary even for pointwise definedness of the
original output; at m = 1 the interpreter allows the zero scale. -/
theorem necessary (I : Interp K) (env : String → K) (guards : ∀ g∈rule11.conditions, g.Holds I env)
    (ok : Defined I env rule11.result) : env "b"≠0 ∨ env "m"=1 := by
  obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [rule11,Lp42OddWeight.lowerHalf]))
  by_cases b0 : env "b"=0
  · right
    by_cases hj : j=0
    · simpa [hj] using val
    · have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
      simp [rule11,Defined,eval,im,half,b0,zero_zpow _ hj] at ok
  · exact Or.inl b0

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r1124c19_proof (I : Interp K) : AntiderivSubstHolds I "x" rule19.conditions rule19.body rule19.result rule19.integrals rule19.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rule19,Defined,eval,i2,i4,im,sq,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rule19,Defined,eval,i2,i4,im,sq,hp,hq] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule19,Defined,eval,i2,i4,im,sq,hp,hq] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule19,Defined,eval,i2,i4,im,sq,hp,hq] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [rule19,Defined,eval,i2,i4,im,sq,hp,hq]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rule19,Defined,eval,i2,i4,im,sq,hp,hq]
      ring

theorem rule19_real : rule19.Holds .real := r1124c19_proof Interp.real

theorem rule19_complex : rule19.Holds .complex := r1124c19_proof Interp.complex

theorem r1124c20_proof (I : Interp K) : AntiderivSubstHolds I "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [rule20,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rule20,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rule20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rule20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rule20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [rule20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rule20,Defined,eval,i2,i4,im,sq,hm,half,hp,hq]
      rw [← Lp42SquareSubstitution.weight j t avoid]
      ring

theorem rule20_real : rule20.Holds .real := r1124c20_proof Interp.real

theorem rule20_complex : rule20.Holds .complex := r1124c20_proof Interp.complex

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #24: raising `m` by 4 and lowering `p` by 1. -/
theorem rubi1124r24_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬(e) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd4.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) hbc.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t ^ 2) (p + (-1)) = P.pow (c + d * t ^ 2) p / (c + d * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e * t) (m + 4) = P.pow (e * t) m * (e * t) ^ 4 :=
    K.pow_shift hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize P.pow (e * t) (m + 1) = W5 at *
  generalize P.pow (e * t) (m + 4) = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi1124r24_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rubi1124r24_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 1.1.3.4 #5: rewriting as the same integral. -/
theorem rubi1134r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.noInt_4 I, false_or] at *
  tauto

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi1134r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi1134r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.4 #8: rewriting as the same integral. -/
theorem rubi1134r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body rule18.result
      rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.noInt_3_4 I, false_or] at *
  tauto

theorem rule18_fractional_real : rule18.HoldsF .real :=
  rubi1134r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rubi1134r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.4 #40: rewriting as the same integral. -/
theorem rubi1124r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      rule21.body rule21.result
      rule21.integrals := by
  intro env hcs t hF
  simp [rule21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rubi1124r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rubi1124r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1124r28` with the condition `a ≠ 0`. -/
def rule9_nondegenerate : CRule :=
  { rule9 with
    id := rule9.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #28: raising `m` by 4. -/
theorem rubi1124r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
        rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, rule9, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬(e) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2)
    hd3.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e * t) (m + 4) = P.pow (e * t) m * (e * t) ^ 4 :=
    K.pow_shift hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize P.pow (e * t) (m + 1) = W5 at *
  generalize P.pow (e * t) (m + 4) = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real
  :=
  rubi1124r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF
  .complex :=
  rubi1124r28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1124r43` with the condition `a ≠ 0`. -/
def rule25_nondegenerate : CRule :=
  { rule25 with
    id := rule25.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .or (.nint (.var "p")) (.ge (.var "p") (.int (-1)))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #43: raising `m` by 2. -/
theorem rubi1124r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions
      rule25_nondegenerate.body
        rule25_nondegenerate.result
      rule25_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule25_nondegenerate, rule25, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real
  :=
  rubi1124r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule25_nondegenerate_fractional_complex : rule25_nondegenerate.HoldsF
  .complex :=
  rubi1124r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1124r42` with the condition `a ≠ 0`. -/
def rule24_nondegenerate : CRule :=
  { rule24 with
    id := rule24.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.var "m") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #42: raising `m` by 2. -/
theorem rubi1124r42Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body
        rule24_nondegenerate.result
      rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, rule24, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real
  :=
  rubi1124r42Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF
  .complex :=
  rubi1124r42Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1124r26` with the condition `b ≠ 0`. -/
def rule7_nondegenerate : CRule :=
  { rule7 with
    id := rule7.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 3)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #26: lowering `m` by 4 and raising `p` by 1. -/
theorem rubi1124r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
        rule7_nondegenerate.result
      rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, rule7, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd4.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + (-3)) = P.pow (e * t) m / (e * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow (e * t) (m + (-4)) = P.pow (e * t) m / (e * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (e * t) (m + (-3)) = W3 at *
  generalize P.pow (e * t) (m + (-4)) = W4 at *
  generalize P.pow (a + b * t ^ 2) p = W5 at *
  generalize P.pow (c + d * t ^ 2) p = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real
  :=
  rubi1124r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF
  .complex :=
  rubi1124r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_2_4.rule2 _root_.OSR.Rubi.S1_1_2_4.rule3 _root_.OSR.Rubi.S1_1_2_4.rule22
  _root_.OSR.Rubi.S1_1_2_4.rule11 _root_.OSR.Toolkit.scaleGuard
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #1: `(a + b x^2)^p (c + d x^2)^p = (a c + b d x^4)^p` when `b c + a d = 0`. -/
theorem r1124c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body
      rule1.result rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hrel, ha, hc⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * x ^ 4 = (a + b * x ^ 2) * (c + d * x ^ 2) := by
    linear_combination -x ^ 2 * hrel
  have hp (x : 𝕜) := product a c b d (x ^ 2) p ha hc (by linear_combination hrel)
  simp only [hs]
  refine ⟨⟨hX, (hA.and hC).mono fun x h => (hp x h.1 h.2).1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hp t hA.self_of_nhds hC.self_of_nhds).2, mul_assoc]

theorem rule1_fractional_real : rule1.HoldsF .real :=
  r1124c1_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_product

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  r1124c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_product

/-- #2: an elementary antiderivative for `x^3` when `b c + a d = 0`. -/
theorem r1124c2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body
      rule2_nondegenerate.result := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hrel, ⟨hb, hd⟩, hp⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  convert ((Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hCi.self_of_nhds)).const_mul (4 * b * d * (p + 1))⁻¹ using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0]
  generalize P.pow (a + b * t ^ 2) p = U, P.pow (c + d * t ^ 2) p = W
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-2 * U * W * t) * hrel

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  r1124c2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  r1124c2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #3: an elementary antiderivative when `b c + a d = 0` and `m + 4 p + 5 = 0`. -/
theorem r1124c3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body
      rule3_nondegenerate.result := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hm, ⟨⟨ha, hc⟩, he⟩, hp⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  have ht := right_ne_zero_of_mul hX0
  refine ⟨by tauto, ?_⟩
  convert (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hCi.self_of_nhds)).const_mul (-(4 * a * c * e * (p + 1))⁻¹) using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one p hC0]
  obtain rfl : m = -(4 * p) - 5 := by linear_combination hm
  generalize P.pow (e * t) _ = X, P.pow (a + b * t ^ 2) p = U, P.pow (c + d * t ^ 2) p = W
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-2 * X * U * W * t ^ 2 * (p + 1)) * hrel

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  r1124c3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  r1124c3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #22: an elementary antiderivative when `a d (m + 1) = b c (m + 2 p + 3)`. -/
theorem r1124c22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule22_nondegenerate.conditions
      rule22_nondegenerate.body
      rule22_nondegenerate.result := by
  intro env hcs t hF
  simp [rule22_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hrel, -, ⟨ha, he⟩, hm1⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have ht := right_ne_zero_of_mul hX0
  refine ⟨by tauto, ?_⟩
  convert ((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).const_mul (c * (a * e * (m + 1))⁻¹) using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X, P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (X * U * t ^ 2) * hrel

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real :=
  r1124c22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF .complex :=
  r1124c22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #19: the substitution `u = x^2`. -/
theorem r1124c19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule19.conditions rule19.body
      rule19.result rule19.integrals rule19.substs := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hA, hC⟩ := hF
  refine ⟨⟨K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    fun Φ h1 => ?_⟩
  have h2 : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert (h1.comp t h2).const_mul 2⁻¹ using 1
  · rfl
  field_simp

theorem rule19_fractional_real : rule19.HoldsF .real :=
  r1124c19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  r1124c19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #11: the substitution `u = x^2` for an odd `m`. -/
theorem r1124c11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule11_nondegenerate.conditions
      rule11_nondegenerate.body
      rule11_nondegenerate.result rule11_nondegenerate.integrals
        rule11_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule11_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain rfl : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination 2 * hk - (m - 1) * mul_inv_cancel₀ (two_ne_zero (α := 𝕜))
  rw [hk]
  simp only [K.pow_int] at *
  obtain ⟨⟨hX, hB⟩, hC⟩ := hF
  have hB0 := K.ne_zero _ _ hB.self_of_nhds
  have hb := left_ne_zero_of_mul hB0
  have ht : t ≠ 0 := fun h => hB0 (by simp [h])
  have hBk : P.powDefined (0 + b * t ^ 2) (p + k) := by
    simpa using K.shift_defined _ _ k hB.self_of_nhds
  have hBi : ∀ᶠ u in 𝓝 (t ^ 2), P.powDefined (b * u) (p + k) := by
    simpa using K.defined_affine_nhds hBk
  refine ⟨⟨hBi, K.defined_affine_nhds hC.self_of_nhds⟩, fun Φ h1 =>
    ⟨⟨K.int_defined b k hb, Or.inl (zpow_ne_zero k hb)⟩, ?_⟩⟩
  have h2 : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert (h1.comp t h2).const_mul (2 * b ^ k)⁻¹ using 1
  · rfl
  have hbk := zpow_ne_zero k hb
  rw [K.pow_add_int _ _ _ hB0, mul_zpow, zpow_add₀ ht, zpow_mul, zpow_one, zpow_ofNat]
  field_simp

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real :=
  r1124c11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF .complex :=
  r1124c11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k1 : 𝕜) / 2)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + 1) (r := P.pow (-(b * c) / d + b
      * x ^ 2) p * (-(b * c) / d + b * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := p + 1) (r := P.pow (c + d * x ^ 2) p * (c + d
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c) / d + b * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := p + 1 + -1) (r := P.pow (c + d
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 4 * (-(b * c) / d) * c * e * (p + 1) ≠ 0 := by
    rw [show 4 * (-(b * c) / d) * c * e * (p + 1) = ((-4) * b * e * (p + 1)
        * c ^ 2) / (d) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H1))
        (hn1)) (pow_ne_zero _ H5)) (H6)
  have hn3 : 4 * (-(b * c) / d) * c * (p + 1) ≠ 0 := by
    rw [show 4 * (-(b * c) / d) * c * (p + 1) = ((-4) * b * (p + 1) * c ^ 2) / (d) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1))
        (pow_ne_zero _ H5)) (H6)
  refine ⟨⟨⟨H7, hp2.1⟩, hp3.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (-(b * c) / d + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_reduction Laws.real .real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hq1, Hg1, H1, ⟨k1, hi1⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k1 : 𝕜) / 2)
      * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + -1) (r := P.pow (-(b * c) / d + b
      * x ^ 2) p * (-(b * c) / d + b * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := p + -1) (r := P.pow (c + d * x ^ 2) p * (c + d
      * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(b
      * c) / d + b * x ^ 2) p * (-(b * c) / d + b * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := p + -1 * 1) (r := P.pow (c + d * x ^ 2) p
      * (c + d * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H8, hp5.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, mul_ne_zero (H2) (H1)⟩, H1⟩, ?_⟩
  have hx1 : -(b * c) / d + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (-(b * c) / d + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) p = X3 at *
  generalize eD1 : -(b * c) / d + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  generalize eD3 : (k1 : 𝕜) / 2 + 4 * p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_reduction Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_reduction Laws.complex

theorem rule23_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.reduction (derivative% rule23) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, Ho1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (e * x) ((-1) * 2
      * p - 3) * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (e * x) ((-1)
      * 2 * p - 3)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * e * (((-1) * 2 * p - 3) + 1) ≠ 0 := by
    rw [show a * b * e * (((-1) * 2 * p - 3) + 1) = (-2) * a * b * e * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (H2)) (hn1)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, H5⟩, ?_⟩
  have hn3 : ((-1) * 2 * p - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * p - 3) + 1 = (-2) * (p + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : ((-1) * 2 * p - 3) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule23_fractional_real : rule23.HoldsF .real := rule23_reduction Laws.real .real

theorem rule23_fractional_complex : rule23.HoldsF .complex := rule23_reduction Laws.complex .complex

end

end OSR.Rubi.S1_1_2_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_4.rule11_complex : OSR.Rubi.S1_1_2_4.rule11.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_2_4.rule11_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [OSR.Rubi.S1_1_2_4.rule11, OSR.Rubi.S1_1_2_4.rule11_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_4.rule11_nondegenerate_complex

theorem OSR.Rubi.S1_1_2_4.rule11_fractional_complex : OSR.Rubi.S1_1_2_4.rule11.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_4.rule11_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [OSR.Rubi.S1_1_2_4.rule11, OSR.Rubi.S1_1_2_4.rule11_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_4.rule11_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_4.rule11_fractional_real : OSR.Rubi.S1_1_2_4.rule11.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_4.rule11_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [OSR.Rubi.S1_1_2_4.rule11, OSR.Rubi.S1_1_2_4.rule11_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_4.rule11_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_4.rule11_real : OSR.Rubi.S1_1_2_4.rule11.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_4.rule11_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1)))]
    (by simp [OSR.Rubi.S1_1_2_4.rule11, OSR.Rubi.S1_1_2_4.rule11_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule11])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_4.rule11_nondegenerate_real

theorem OSR.Rubi.S1_1_2_4.rule22_complex : OSR.Rubi.S1_1_2_4.rule22.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_2_4.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_4.rule22, OSR.Rubi.S1_1_2_4.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_4.rule22_nondegenerate_complex

theorem OSR.Rubi.S1_1_2_4.rule22_fractional_complex : OSR.Rubi.S1_1_2_4.rule22.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_4.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_4.rule22, OSR.Rubi.S1_1_2_4.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_4.rule22_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_4.rule22_fractional_real : OSR.Rubi.S1_1_2_4.rule22.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_4.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_4.rule22, OSR.Rubi.S1_1_2_4.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_4.rule22_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_4.rule22_real : OSR.Rubi.S1_1_2_4.rule22.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_4.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_4.rule22, OSR.Rubi.S1_1_2_4.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_2_4.rule22])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_4.rule22_nondegenerate_real

theorem OSR.Rubi.S1_1_2_4.rule7_fractional_complex : OSR.Rubi.S1_1_2_4.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_4.rule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule7, OSR.Rubi.S1_1_2_4.rule7_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_4.rule7_fractional_real : OSR.Rubi.S1_1_2_4.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_4.rule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule7, OSR.Rubi.S1_1_2_4.rule7_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_4.rule9_fractional_complex : OSR.Rubi.S1_1_2_4.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_4.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule9, OSR.Rubi.S1_1_2_4.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_4.rule9_fractional_real : OSR.Rubi.S1_1_2_4.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_4.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule9, OSR.Rubi.S1_1_2_4.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_4.rule24_fractional_complex : OSR.Rubi.S1_1_2_4.rule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_4.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule24, OSR.Rubi.S1_1_2_4.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_4.rule24_fractional_real : OSR.Rubi.S1_1_2_4.rule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_4.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule24, OSR.Rubi.S1_1_2_4.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule24_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_4.rule25_fractional_complex : OSR.Rubi.S1_1_2_4.rule25.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_4.rule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule25, OSR.Rubi.S1_1_2_4.rule25_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule25_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_4.rule25_fractional_real : OSR.Rubi.S1_1_2_4.rule25.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_4.rule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_4.rule25, OSR.Rubi.S1_1_2_4.rule25_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_4.rule25_nondegenerate_fractional_real
