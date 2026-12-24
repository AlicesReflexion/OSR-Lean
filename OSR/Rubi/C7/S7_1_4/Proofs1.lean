module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7.Lemmas
public import OSR.Rubi.C7.S7_1.Lemmas
public import OSR.Rubi.C7.S7_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolicSine
public import OSR.Toolkit.RealDerivatives
public import OSR.Toolkit.Statements
public import OSRTest.Calculus
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerSplit
public import OSR.FractionalPower.ComplexArccosh
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_4

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_1_4_r21 with non-degeneracy conditions (numerically checked) -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_7_1_4_r21_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "m", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)),
    .gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19373
  description := "RUBI 7.1.4 #21"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:21" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#21"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_two_mul_add_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1400000 in
theorem rule24_nondegenerate_real : rule24_nondegenerate.Holds .real := by
  apply FinalInverse.localScaleSubst rule24_nondegenerate.body (rule24_nondegenerate.integrals[0]!).2 (rule24_nondegenerate.substs[0]!).2 (FinalInverse.scale rule24_nondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rule24_nondegenerate, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rule24_nondegenerate, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rule24_nondegenerate, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rule24_nondegenerate.conditions[0]! ∈ _ by simp [rule24_nondegenerate])
  ruleSimp [rule24_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g0
  have g2 := hcs _ (show rule24_nondegenerate.conditions[2]! ∈ _ by simp [rule24_nondegenerate])
  ruleSimp [rule24_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g2
  have g4 := hcs _ (show rule24_nondegenerate.conditions[4]! ∈ _ by simp [rule24_nondegenerate])
  ruleSimp [rule24_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g4
  have g5 := hcs _ (show rule24_nondegenerate.conditions[5]! ∈ _ by simp [rule24_nondegenerate])
  ruleSimp [rule24_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rule24_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have mpos : 0 < km := by exact_mod_cast g4
  have hc : env "c"≠0 := by
    intro zz
    have nz : (env "c")^(km+1) ≠0 := by assumption
    apply nz
    rw [zz, zero_zpow _ (by omega : km+1≠0)]
  have pint : 0 ≤ kp := by
    have hr : (-1:ℝ) < kp := by linarith only [g2]
    have hi : (-1:ℤ)<kp := by exact_mod_cast hr
    omega
  have phase := FinalInverse.recover (env "a") (env "b") (Real.arsinh (env "c"*t)) hb
  have rad (w:ℝ) : 0 < 1+(env "c")^2*w^2 := by positivity
  have r0 := (Real.sqrt_pos.2 (rad t)).ne'
  have r2 := Real.sq_sqrt (rad t).le
  have hbase := Real.sinh_arsinh (env "c"*t)
  have hroot := Real.cosh_arsinh (env "c"*t)
  rw [mul_pow] at hroot
  have fac (w:ℝ) : env "d"+env "e"*w^2=env "d"*(1+(env "c")^2*w^2) := by rw [g0]; ring
  refine ⟨(env "b"*(env "c")^(km+1))⁻¹*(env "d")^kp,(env "b"*env "c")*(Real.sqrt (1+(env "c")^2*t^2))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [rule24_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have wpos := rad w
    have wn := wpos.ne'
    have wp := zpow_ne_zero kp wn
    simp only [fac,mul_zpow]
    ruleSimp [wp,wn]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arsinh (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arsinh (env "c"*t)), Defined Interp.real (Function.update env "x" u) (rule24_nondegenerate.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rule24_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arsinh (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+(env "c")^2*t^2))⁻¹) t
    apply (((((RealDerivatives.arsinh_strict _).hasDerivAt.comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a"))).congr_deriv
    rw [mul_pow]
    ring
  · ruleSimp [rule24_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, em, ep, en,phase,hroot,hbase]
    rw [Toolkit.real_zpow_two_mul_add_one _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [Toolkit.real_zpow_add_one_of (x:=env "c") (m:=km) (fun _ => hc)]
    finishField

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule5_counterexample_real : ¬ rule5.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" rule5.conditions rule5.body rule5.result rule5.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false) (1/2) Toolkit.asinhLogWeight_witness.1 Toolkit.asinhLogWeight_witness.2.1
  exact ⟨rule5.integrals[0]!, by simp [rule5],Toolkit.asinhLogWeight_no_residual _ Toolkit.asinhLogWeight_witness.1 (1/2)⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule9_real : rule9.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule9.conditions rule9.body rule9.result rule9.integrals
  intro env gs t source
  have g0:=gs _ (show rule9.conditions[0]! ∈ rule9.conditions by simp [rule9])
  have g1:=gs _ (show rule9.conditions[1]! ∈ rule9.conditions by simp [rule9])
  have g2:=gs _ (show rule9.conditions[2]! ∈ rule9.conditions by simp [rule9])
  norm_num [rule9,Defined,eval,Interp.real,Cond.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [rule9,Defined,eval,Interp.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rule9,Defined,eval,Interp.real,hm,mm,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*((env "c")^2) := by linarith
  have pos : 0<1+((env "c")^2)*t^2 := by positivity
  have hs:=source.self_of_nhds
  norm_num [rule9,Defined,eval,Interp.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+((env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.lp52HyperKernel_scaleRoot 1 (env "d") (env "d") ((env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+((env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arsinh (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+((env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+((env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arsinh (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arsinh (env "c"*t)).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arsinh (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rule9,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega

    rcases hl with rfl | rfl <;> norm_num [rule9,Defined,eval,Interp.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega

    norm_num [rule9,Defined,eval,Interp.real,hm,mm,hn,recEnv,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢;grind
  · have sr:=slopes _ (show rule9.integrals[0]!∈rule9.integrals by simp [rule9])
    have ss:=slopes _ (show rule9.integrals[1]!∈rule9.integrals by simp [rule9])
    norm_num [rule9,Defined,eval,Interp.real,hm,mm,hn,hj,hm1,hm2,recEnv] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      simp only [neg_mul,div_eq_mul_inv]
    have result := Toolkit.weightedRootKernel R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) ((env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (Toolkit.lp52HyperKernel_radicalSlope _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt (1 + (env "c")^2*z^2)=S at nz ⊢
    field_simp [nz,hf,hcM]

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus

/-- Not the exported rule: an adjusted form of `rule17_nondegenerate` used for other variants. -/
def rule17_nondegenerate_proposal : CRule :=
  { Toolkit.rubi714r15Nondeg with
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int (-1)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))] }

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.NextInv OSR.Next2Hyper OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
local macro "coeffGuard" : tactic => `(tactic| (repeat' apply And.intro) <;> underGuard)
local macro "reduceDerivative" : tactic =>
  `(tactic| simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right, Pi.mul_apply])
local macro "nearGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega |
    (intro hh; first | assumption | (exfalso; omega)) | (solve | linarith) | skip)
local macro "hyperGuard" : tactic =>
  `(tactic| first | assumption | omega | positivity | (intro hh; exfalso; omega) |
    (solve | tauto) | (solve | linarith) | grind -ring (ematch := 0))

set_option maxHeartbeats 1600000 in
theorem rubi714r15Nondeg_real : rule17_nondegenerate_proposal.Holds .real := by
  refine openDerivative rule17_nondegenerate_proposal.body (explicitPart rule17_nondegenerate_proposal.result) ((rule17_nondegenerate_proposal.integrals[0]!).2)
    (coefficient rule17_nondegenerate_proposal.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rule17_nondegenerate_proposal, Toolkit.rubi714r15Nondeg, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rule17_nondegenerate_proposal, Toolkit.rubi714r15Nondeg, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rule17_nondegenerate_proposal, Toolkit.rubi714r15Nondeg, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep, en] at g3
  have hB (w:ℝ) : 0 < 1+(env "c")^2*w^2 := by positivity
  have hsr := (Real.sqrt_pos.2 (hB t)).ne'
  have hsq := Real.sq_sqrt (hB t).le
  have hdV : HasDerivAt (fun w => env "a"+env "b"*Real.arsinh (env "c"*w))
      (env "b"*env "c"*(Real.sqrt (1+(env "c")^2*t^2))⁻¹) t := by
    apply (((((RealDerivatives.arsinh_strict _).hasDerivAt.comp t (Toolkit.smul (env "c") t)).const_mul _).const_add _)).congr_deriv
    rw [mul_pow]
    ring
  have hnneg : kn < -1 := by exact_mod_cast g1
  have rel : (km:ℝ) = -2*(kp:ℝ)-1 := by linarith only [g2]
  have imrel : km = -2*kp-1 := by exact_mod_cast rel
  have he : env "e" = ((env "c")^2*env "d") := by linarith only [g0]
  have fact : (env "d"+env "e"*t^2) = env "d"*(1+(env "c")^2*t^2) := by rw [he]; ring
  have hw := hF.self_of_nhds
  invSimp [rule17_nondegenerate_proposal, Toolkit.rubi714r15Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have domz : km<0 → (env "f"*t) ≠ 0 := by intro hm; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  have domv : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*t)) ≠ 0 := by assumption
  have domd : kp<0 → env "d"≠0 := by intro hi hz; apply domq hi; rw [fact,hz,zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rule17_nondegenerate_proposal, Toolkit.rubi714r15Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF] with w hw
    invSimp [rule17_nondegenerate_proposal, Toolkit.rubi714r15Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sb := hB w
    have hsf := (Real.sqrt_pos.mpr sb).ne'
    have sbne := sb.ne'
    have sble := sb.le
    have qn : kp<0 → (env "d"+env "e"*w^2) ≠0 := by assumption
    have qs : kp+1<0 → (env "d"+env "e"*w^2) ≠0 := fun hh => qn (by omega)
    have fm : km<0 → env "f"≠0 ∧ w≠0 := by assumption
    have fmone : km+1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmtwo : km+2<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmpred : km-1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have below : km<1 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have vn : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*w))≠0 := by assumption
    have vs : kn+1<0 → (env "a"+env "b"*Real.arsinh (env "c"*w))≠0 := fun hh => vn (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rule17_nondegenerate_proposal, Toolkit.rubi714r15Nondeg, explicitPart, coefficient, eval, Defined, Interp.real, em, ep, en]
    have hq := Toolkit.zp (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t) kp domq
    have hr := (Toolkit.hasDerivAt_real_even_quadratic 1 ((env "c")^2) t).sqrt (hB t).ne'
    have hv := Toolkit.zp hdV (kn+1) (by intro hh; exact domv (by omega))
    have hz := Toolkit.zp (Toolkit.smul (env "f") t) km domz
    apply ((((hz.mul hr).mul hq).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [Toolkit.real_zpow_add_one_of domv, predPower (x:=(env "f"*t)) (k:=km) (by intro h; exact domz (by omega))]
    rw [fact]
    simp only [mul_zpow]
    rw [predPower (x:=(1+(env "c")^2*t^2)) (k:=kp) (fun _ => (hB t).ne')]
    generalize (1+(env "c")^2*t^2)^(kp-1)=P
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))=V
    generalize (env "f"*t)^(km-1)=M
    generalize Real.sqrt (1+(env "c")^2*t^2)=R at hsr hsq ⊢
    rw [he]
    by_cases hpzero : kp=0
    · subst kp
      simp at rel ⊢
      rw [rel]
      field_simp [*]
      ring_nf
      simp only [hsq]
      ring
    · rw [predPower (x:=env "d") (k:=kp) (fun h => domd (by omega))]
      generalize (env "d")^(kp-1)=D
      field_simp [*]
      rw [rel]
      ring_nf
      simp only [hsq]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_half_eq_none
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

def sample (m n e : ℤ) : String → ℝ
  | "m" => m | "n" => n | "p" => 0 | "e" => e | "e2" => -1 | _ => 1

def Admits (r : CRule) (ρ : String → ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
  ∀ᶠ w in 𝓝 (2:ℝ), Defined Interp.real (Function.update ρ "x" w) r.body

theorem rubi714r15Nondeg_admissible : Admits Toolkit.rubi714r15Nondeg (sample (-1) (-2) (1)) := by
  constructor
  · intro c hc
    simp only [Toolkit.rubi714r15Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Toolkit.rubi714r15Nondeg, Defined, eval, Interp.real, sample]
    all_goals sampleBounds

/-- `S7_1_4.rule17_nondegenerate`, stated through its shared definition. -/
def rule17_nondegenerate : CRule := Toolkit.rubi714r15Nondeg

/-- counterexample: Residual I1 uses a non-integer exponent at an admissible input. -/
theorem rule17_nondegenerate_counterexample_real : ¬ rule17_nondegenerate.Holds .real := by
  show ¬ Toolkit.rubi714r15Nondeg.Holds .real
  show ¬ AntiderivRecHolds Interp.real "x" Toolkit.rubi714r15Nondeg.conditions Toolkit.rubi714r15Nondeg.body Toolkit.rubi714r15Nondeg.result Toolkit.rubi714r15Nondeg.integrals
  have w := rubi714r15Nondeg_admissible
  apply not_antiderivRecHolds_integrand _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [Toolkit.rubi714r15Nondeg, Defined, eval, Interp.real, sample]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_1_4_r17 with non-degeneracy conditions (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_7_1_4_r17_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "n")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.var "e") (.var "m")) (.int 0)]
  priority := 12325
  description := "RUBI 7.1.4 #17"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:17" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#17"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule20_nondegenerate.conditions rule20_nondegenerate.body rule20_nondegenerate.result rule20_nondegenerate.integrals
  intro env hc t hF
  have ii : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hm : intValue? (env "m") with _ | m
  · have H := hF.self_of_nhds
    ruleNorm [rule20_nondegenerate, Defined, eval, Interp.real, hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := hF.self_of_nhds
    ruleNorm [rule20_nondegenerate, Defined, eval, Interp.real, hn] at H
  have em := (intValue?_eq _ _).mp hm
  have en := (intValue?_eq _ _).mp hn
  have hm1 : intValue? (env "m"+ -1) = some (m-1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+ -2) = some (m-2) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+ -1) = some (n-1) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have g0 := hc _ (show rule20_nondegenerate.conditions[0]! ∈ rule20_nondegenerate.conditions by simp [rule20_nondegenerate])
  have g1 := hc _ (show rule20_nondegenerate.conditions[1]! ∈ rule20_nondegenerate.conditions by simp [rule20_nondegenerate])
  have g3 := hc _ (show rule20_nondegenerate.conditions[3]! ∈ rule20_nondegenerate.conditions by simp [rule20_nondegenerate])
  have g4 := hc _ (show rule20_nondegenerate.conditions[4]! ∈ rule20_nondegenerate.conditions by simp [rule20_nondegenerate])
  ruleNorm [rule20_nondegenerate, Cond.Holds, Defined, eval, Interp.real, ii, im] at g0 g1 g3 g4
  have mpos : (1:ℤ) < m := by rw [em] at g3; exact_mod_cast g3
  have npos : (0:ℤ) < n := by rw [en] at g1; exact_mod_cast g1
  have hD := hF.self_of_nhds
  ruleNorm [rule20_nondegenerate, Defined, eval, Interp.real, ii, im, hm, hn] at hD
  have radpos : 0 < env "d"+env "e"*t^2 := by
    by_contra! h
    have hh := Real.sqrt_eq_zero'.2 h
    tauto
  have fac (x : ℝ) : env "d"+env "e"*x^2 = env "d"*(1+env "c"^2*x^2) := by rw [g0]; ring
  have positive (x : ℝ) : 0 < 1+env "c"^2*x^2 := by positivity
  have dpos : 0 < env "d" := (mul_pos_iff_of_pos_right (positive t)).mp ((fac t) ▸ radpos)
  have cne : env "c" ≠ 0 := by intro hz; simp [hz] at g0; exact g4.1 g0
  have roots (x : ℝ) : Real.sqrt (env "d"+env "e"*x^2) =
      Real.sqrt (env "d")*Real.sqrt (1+env "c"^2*x^2) := by rw [fac, Real.sqrt_mul dpos.le]
  have hroots (x : ℝ) : Real.sqrt (1+env "c"^2*x^2) ≠ 0 := (Real.sqrt_pos.2 (positive x)).ne'
  have rd := (Real.sqrt_pos.2 dpos).ne'
  constructor
  · intro i hi
    simp [rule20_nondegenerate] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with v hv <;>
      ruleNorm [rule20_nondegenerate, Defined, eval, Interp.real, ii, im, hm, hn, hm1, hm2, hn1] at hv ⊢ <;> grind only
  · intro Φ hΦ
    have hI := hΦ _ (show rule20_nondegenerate.integrals[0]! ∈ rule20_nondegenerate.integrals by simp [rule20_nondegenerate])
    have hJ := hΦ _ (show rule20_nondegenerate.integrals[1]! ∈ rule20_nondegenerate.integrals by simp [rule20_nondegenerate])
    constructor
    · filter_upwards [hF] with v hv
      have hh := positive v
      ruleNorm [rule20_nondegenerate, recEnv, Defined, eval, Interp.real, ii, im, hm, hn, hm1, hm2, hn1] at hv ⊢
      grind only
    · ruleNorm [rule20_nondegenerate, recEnv, eval, Interp.real, ii, im, hm, hn, hm1, hm2, hn1] at hI hJ ⊢
      have ratio (w : ℝ) : Real.sqrt (1+env "c"^2*w^2) * (Real.sqrt (env "d"+env "e"*w^2))⁻¹ =
          (Real.sqrt (env "d"))⁻¹ := by rw [roots]; field_simp [rd, hroots w]
      simp only [ratio]
      have hl := (hasDerivAt_id t).const_mul (env "f")
      have hp := (hasDerivAt_zpow (m-1) (env "f"*t) (Or.inr (by omega))).comp t hl
      have hd := (((hasDerivAt_id t).pow 2).const_mul (env "e")).const_add (env "d")
      have hroot := hd.sqrt radpos.ne'
      have ha := (((RealDerivatives.arsinh_strict (env "c"*t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
      have hu := (hasDerivAt_zpow n (env "a"+env "b"*Real.arsinh (env "c"*t)) (Or.inr (by omega))).comp t ha
      have hE := ((((hp.const_mul (env "f")).mul hroot).mul hu).mul_const ((env "m")⁻¹*(env "e")⁻¹))
      have hC := (hI.const_mul (env "b"*env "f"*env "n"*((env "m")⁻¹*(env "c")⁻¹)*(Real.sqrt (env "d"))⁻¹)).neg
      have hK := (hJ.const_mul (env "f"^2*(env "m"+ -1)*((env "m")⁻¹*(env "c"^2)⁻¹))).neg
      apply ((hE.add hC).add hK).congr_deriv
      ruleNorm [Function.comp_apply, id_eq, Pi.pow_apply, Pi.mul_apply, mul_pow, ← em, ← en]
      have hx1 : (env "f"*t)^(m-1) = (env "f"*t)^(m-2)*(env "f"*t) := by
        simpa only [show m-2+1=m-1 by omega] using (Toolkit.real_zpow_add_one_of (x:=env "f"*t) (m:=m-2) (by omega))
      have hx := NextInv.predPower (x:=env "f"*t) (k:=m) (by omega)
      have hn' := NextInv.predPower (x:=env "a"+env "b"*Real.arsinh (env "c"*t)) (k:=n) (by omega)
      simp only [show m-1-1=m-2 by omega, hx, hx1, hn', roots]
      have Q0 := hroots t
      have Qsq := Real.sq_sqrt (positive t).le
      have Dsq := Real.sq_sqrt dpos.le
      generalize (env "f"*t)^(m-2) = P
      generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^(n-1) = U
      generalize (env "a"+env "b"*Real.arsinh (env "c"*t)) = V
      generalize Real.sqrt (env "d") = D at rd Dsq ⊢
      generalize Real.sqrt (1+env "c"^2*t^2) = Q at Qsq Q0 ⊢
      rw [g0]
      field_simp [rd, Q0, cne, dpos.ne', g4.2]
      grobner

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi_7_1_4_r15_nondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rule17_nondegenerateCorrected : CRule := { rule17_nondegenerate_proposal with
  id := rule17_nondegenerate_proposal.id ++ "_corrected"
  provenance := { rule17_nondegenerate_proposal.provenance with method := .derived } }

theorem rule17_nondegenerateCorrected_real : rule17_nondegenerateCorrected.Holds .real := rubi714r15Nondeg_real

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_1_4_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_7_1_4_r1_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .tanh (.var "x"))))]
  substs := [("I1", (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19053
  description := "RUBI 7.1.4 #1"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:1" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#1"

/-- integration.rubi_7_1_4_r23 with non-degeneracy conditions (numerically checked) -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_7_1_4_r23_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9925
  description := "RUBI 7.1.4 #23"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:23" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#23"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule1_nondegenerate.conditions
    rule1_nondegenerate.body rule1_nondegenerate.result rule1_nondegenerate.integrals
    rule1_nondegenerate.substs
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hkn
  have hk : 0 < k := by rw [hn] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkn, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    exact h
  have hD0 := hD t hF.self_of_nhds
  have hsub : substAt Interp.real env rule1_nondegenerate.substs "x" "I1" t =
      Real.arsinh (env "c" * t) := by
    simp [rule1_nondegenerate, substAt, eval, Interp.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule1_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, Interp.real]
    · filter_upwards with u
      simp [Defined, eval, Interp.real, hkn, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule1_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hW]
    · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
            Real.tanh (Real.arsinh (env "c" * t))) (Real.arsinh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkn,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_arsinh_mul (env "c") t)).const_mul (env "e")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule1_nondegenerate.integrals.map (·.1))
            rule1_nondegenerate.substs Φ "x" w) rule1_nondegenerate.result) =
          fun w => (env "e")⁻¹ * Φ "I1" (Real.arsinh (env "c" * w)) := by
        funext w
        simp [rule1_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval Interp.real (Function.update env "x" t) rule1_nondegenerate.body =
          t * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
            (env "d" + env "e" * t ^ 2)⁻¹ := by
        simp [rule1_nondegenerate, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      rw [hEF]
      have hQ : 0 < 1 + env "c" ^ 2 * t ^ 2 := by positivity
      have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
      have hS2 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ^ 2 = 1 + env "c" ^ 2 * t ^ 2 :=
        Real.sq_sqrt hQ.le
      have hcz : env "c" ≠ 0 := by
        intro h; apply hW; rw [hrel, h]; ring
      have hd : env "d" ≠ 0 := by
        intro h; apply hW; rw [hrel, h]; ring
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh, mul_pow, hrel]
      have hD1 : env "d" + env "c" ^ 2 * env "d" * t ^ 2 ≠ 0 := by rwa [hrel] at hD0
      generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
      generalize Real.sqrt (1 + env "c" ^ 2 * t ^ 2) = S at hS0 hS2 ⊢
      field_simp
      rw [hS2]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule26_nondegenerate_real : rule26_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule26_nondegenerate.conditions rule26_nondegenerate.body
    rule26_nondegenerate.result rule26_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and] at hW'
  obtain ⟨he, hp1⟩ := hW'
  rcases hkp : intValue? (env "p") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (j : ℝ) := (intValue?_eq _ _).1 hkp
  have ep1 : intValue? (env "p" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule26_nondegenerate.body →
      (j < 0 → env "d" + env "e" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rule26_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_two] at h
    exact h
  have hD0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hDw := hD w hw
    have hS : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    simp [Defined, eval, Interp.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hS.le, hS.ne']
    exact fun h => hDw (hj1' h)
  · filter_upwards [hF] with w hw
    have hDw := hD w hw
    simp [rule26_nondegenerate, Defined, eval, recEnv, Interp.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hp1]
    exact fun h => hDw (hj1' h)
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (j + 1) *
        (Real.sqrt (1 + env "c" ^ 2 * t ^ 2))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule26_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule26_nondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (j + 1) *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) * (2 * env "e" * (env "p" + 1))⁻¹ +
          -(env "b" * env "c") * (2 * env "e" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule26_nondegenerate, eval, recEnv, Interp.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule26_nondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) := by
      simp [rule26_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hor : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hD0 hj)
      · exact Or.inr (by omega)
    have hDq := (hasDerivAt_zpow (j + 1) _ hor).comp t (Toolkit.hasDerivAt_real_even_quadratic_alt (env "d") (env "e") t)
    refine (((hDq.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hjr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "d" + env "e" * t ^ 2) ^ j = R
    generalize (env "d" + env "e" * t ^ 2) ^ (j + 1) = R1
    generalize env "a" + env "b" * Real.arsinh (env "c" * t) = A
    field_simp
    ring

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rule25_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p 2⁻¹ hD (L.root_pow _ 2⁻¹ hr h0)
  rw [one_mul, a2, L.pow_half _ h0]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rule25_fractional_real : rule25.HoldsF .real := rule25_linear Laws.real root_of_not_int_real

theorem rule25_fractional_complex : rule25.HoldsF .complex := rule25_linear Laws.complex root_of_not_int_complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.4 #23: raising `p` by 1. -/
theorem rubi714r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions
      rule26_nondegenerate.body rule26_nondegenerate.result
      rule26_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule26_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne hbbr2.self_of_nhds (K.ne_of_closed_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_of_closed_neg_one hbbs2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2] with x hba hbb hbbr2 hbbs2
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_of_closed_neg_one hbbs2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (p + 1) = P.pow (d + e * t ^ 2) p * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbr2 hbbs2 hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (p + 1) = W1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real :=
  rubi714r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF .complex :=
  rubi714r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.1.4 #17: splitting into two integrals. -/
theorem rubi714r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body rule20_nondegenerate.result
      rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hi1, hl1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬(c ^ 2 * d) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (((((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr5.self_of_nhds hbbs5u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbe0)).const_mul _).fun_mul
    h1).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbr5 hbbs5 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbbs5u0 (by linear_combination -hbd2 + kk ^ 2 * hbbr52)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  field_simp
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbbr52]
  field_simp
  grind

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  rubi714r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  rubi714r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.1.4 #15: lowering `m` by 1 and raising `n` by 1. -/
theorem c714r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (rp : RootPow I P) (rm : RootMul I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerateCorrected.conditions
      rule17_nondegenerateCorrected.body rule17_nondegenerateCorrected.result
      rule17_nondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerateCorrected, rule17_nondegenerate_proposal,
    Toolkit.rubi714r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, he2, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbcn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbw6 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c ^ 2 * x ^ 2) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne h1 (K.ne_of_closed_neg_one h2))
  have hbw60 := K.ne_zero _ _ hbw6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c ^ 2 * x ^ 2) (p + (-1)) :=
    hbw6.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + c ^ 2 * d * t ^ 2) p =
        P.pow d p * P.pow (1 + c ^ 2 * t ^ 2) p := by
    have h := hbb.self_of_nhds
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => 1 + c ^ 2 * v ^ 2)
    (ic.root _ hbcr4.self_of_nhds hbcs4u0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => d + c ^ 2 * d * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hd3.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hbc.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n * (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (1 + c ^ 2 * t ^ 2) (p + (-1)) = P.pow (1 + c ^ 2 * t ^ 2) p /
    (1 + c ^ 2 * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbw60 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbw60)).symm
  have hp3 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbw6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize P.pow (1 + c ^ 2 * t ^ 2) (p + (-1)) = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) p = W4 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize P.pow (1 + c ^ 2 * t ^ 2) p = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (f * t) m = W7 at *
  generalize P.pow d p = W8 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + c ^ 2 * d * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  generalize hz7 : 1 + c ^ 2 * t ^ 2 = z7 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4 hz7
  grind

theorem rule17_nondegenerateCorrected_fractional_real : rule17_nondegenerateCorrected.HoldsF .real :=
  c714r15_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real RootPow.real RootMul.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 7.1.4 #9: splitting into two integrals. -/
theorem asinhWeightedRoot_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule9.conditions
      rule9.body rule9.result
      rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbcn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbcr4, hbcs4] with x hba hbb hbc hbd hbcr4 hbcs4
    have hba0 := K.ne_zero _ _ hba
    have hbd0 := K.ne_zero _ _ hbd
    have hbcs40 := K.ne_of_closed_neg_one hbcs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hbb2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v))
    hbd.self_of_nhds (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2)
    hbc.self_of_nhds (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbcs40)).const_mul
    _).fun_mul h1).fun_neg)).fun_add (((((chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbcs40)).const_mul
    _).fun_mul h2).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbcr4 hbcs4 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbcs4u0 (by linear_combination -hbb2 + kk ^ 2 * hbcr42)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbcr42]
  field_simp
  grind

theorem rule9_fractional_real : rule9.HoldsF .real :=
  asinhWeightedRoot_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  asinhWeightedRoot_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `arsinh (c x)` has derivative `c / √(1 + c² x²)`. -/
theorem arsinh_d (c t : ℝ) :
    HasDerivAt (fun w => Real.arsinh (c * w)) (c * (Real.sqrt (1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have hA := (Real.hasDerivAt_arsinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow]
  ring

/-- `d + c² d x²` splits as `d (1 + c² x²)` under a power, for `d > 0` or an integer power. -/
theorem vsplit' {d c x p : ℝ} (h : 0 < d ∨ ∃ k : ℤ, p = k) :
    (d + c ^ 2 * d * x ^ 2) ^ p = d ^ p * (1 + c ^ 2 * x ^ 2) ^ p := by
  rcases h with h | ⟨k, rfl⟩
  · rw [show d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) by ring,
      Real.mul_rpow h.le (by positivity)]
  · exact Toolkit.vsplit k

theorem half_pow {u p : ℝ} (hu : 0 < u) : u ^ (p + -2⁻¹) = u ^ p * (√u)⁻¹ := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  norm_num

/-- 7.1.4 #6, recurrence for `(f x)^m (d + e x²)^p (a + b arsinh(c x))` with `e = c² d`, an
integer `p > 0` and odd `m < -1`. -/
theorem rule6_fractional_real : rule6.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule6.conditions
    rule6.body rule6.result
      rule6.integrals
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsinh_eq] at *
  obtain ⟨⟨hF0, hQ⟩, hS⟩ := hF
  obtain ⟨he, ⟨pk, hpk⟩, hp, -, hm⟩ := hcs
  have hpi : p = pk := (Interp.real.toInt?_eq _ _).1 hpk
  change 0 < p at hp
  change (m + 1) * 2⁻¹ < 0 at hm
  subst he hpi
  have hm1 : m + 1 ≠ 0 := by linarith
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 2 = ↑k := by
    simpa using hFj 2
  have hQ0 : d + c ^ 2 * d * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hQm : ∀ᶠ x in 𝓝 t, 0 < d + c ^ 2 * d * x ^ 2 ∨
      d + c ^ 2 * d * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (pk : ℝ) + -1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h => ⟨h.1, ⟨pk - 1, by push_cast; ring⟩⟩
  have hV : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c ^ 2 * x ^ 2 ∨
      1 + c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => Filter.Eventually.of_forall fun x => Or.inl (by positivity)
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hV _
  · repeat' apply And.intro
    all_goals first | assumption | (right; exact ⟨hd0, pk, rfl⟩) | (left; simp [hf0, hm1])
  have hV0 : 0 < 1 + c ^ 2 * t ^ 2 := by positivity
  have dQ : HasDerivAt (fun x => d + c ^ 2 * d * x ^ 2) (c ^ 2 * d * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (c ^ 2 * d)).const_add d).congr_deriv ?_
    push_cast
    ring
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dQp := dQ.rpow_const (p := (pk : ℝ)) (Or.inl hQ0)
  have dA := ((arsinh_d c t).const_mul b).const_add a
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dQp
  have main := ((((dFm.mul dQp).mul dA).const_mul (f * (m + 1))⁻¹).sub
    (i1.const_mul (b * c * d ^ (pk : ℝ) * (f * (m + 1))⁻¹))).sub
      (i2.const_mul (2 * (c ^ 2 * d) * pk * (f ^ 2 * (m + 1))⁻¹))
  refine (main.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  · have v0 : √(1 + c ^ 2 * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hV0
    have V0 : (1 + c ^ 2 * t ^ 2) ^ (pk : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hV0 _).ne'
    have D0 : d ^ (pk : ℝ) ≠ 0 := by
      rw [Real.rpow_intCast]
      exact zpow_ne_zero _ hd0
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    have eQ : (d + c ^ 2 * d * t ^ 2) ^ (pk : ℝ) =
        (d + c ^ 2 * d * t ^ 2) ^ ((pk : ℝ) + -1) * (d + c ^ 2 * d * t ^ 2) := by
      rw [← Real.rpow_add_one hQ0]
      ring_nf
    have hdp : d ^ (pk : ℝ) =
        (d + c ^ 2 * d * t ^ 2) ^ (pk : ℝ) * ((1 + c ^ 2 * t ^ 2) ^ (pk : ℝ))⁻¹ := by
      rw [Toolkit.vsplit pk]
      field_simp
    simp only [Pi.mul_apply]
    rw [eF2, eF1, half_pow hV0, hdp, eQ]
    generalize (1 + c ^ 2 * t ^ 2) ^ (pk : ℝ) = V at V0 ⊢
    generalize √(1 + c ^ 2 * t ^ 2) = v at v0 ⊢
    field_simp
    ring

/-- 7.1.4 #9, recurrence for `(f x)^m (d + e x²)^p (a + b arsinh(c x))^n` with `e = c² d`,
`p > 0` and `m < -1`. -/
theorem rule11_fractional_real : rule11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule11.conditions
    rule11.body rule11.result
      rule11.integrals
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsinh_eq] at *
  obtain ⟨⟨hF0, hQ⟩, hS, hA⟩ := hF
  obtain ⟨he, hn, hp, hm⟩ := hcs
  change 0 < n at hn
  change 0 < p at hp
  change m < -1 at hm
  subst he
  have hm1 : m + 1 ≠ 0 := by linarith
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 2 = ↑k := by
    simpa using hFj 2
  have hQ0 : d + c ^ 2 * d * t ^ 2 ≠ 0 := by
    rcases hQ.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hQ0
  have hdk : 0 < d ∨ ∃ k : ℤ, p = k := by
    rcases hQ.self_of_nhds with h | h
    · left
      rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) by ring] at h
      exact pos_of_mul_pos_left h (by positivity)
    · exact Or.inr h.2
  have hQm : ∀ᶠ x in 𝓝 t, 0 < d + c ^ 2 * d * x ^ 2 ∨
      d + c ^ 2 * d * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, p + -1 = ↑k :=
    hQ.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arsinh (c * x) ∨
      a + b * Real.arsinh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hV : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c ^ 2 * x ^ 2 ∨
      1 + c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => Filter.Eventually.of_forall fun x => Or.inl (by positivity)
  have hVp : ∀ᶠ x in 𝓝 t, ¬(1 + c ^ 2 * x ^ 2) ^ p = 0 ∨ 0 < (1 + c ^ 2 * x ^ 2) ^ p ∨
      (1 + c ^ 2 * x ^ 2) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    Filter.Eventually.of_forall fun x => Or.inl (Real.rpow_pos_of_pos (by positivity) _).ne'
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hV _
  · repeat' apply And.intro
    all_goals first | assumption | exact hV _ | (left; simp [hf0, hm1])
  have hV0 : 0 < 1 + c ^ 2 * t ^ 2 := by positivity
  have hA0 : a + b * Real.arsinh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + c ^ 2 * d * x ^ 2) (c ^ 2 * d * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (c ^ 2 * d)).const_add d).congr_deriv ?_
    push_cast
    ring
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dQp := dQ.rpow_const (p := p) (Or.inl hQ0)
  have dA := (((arsinh_d c t).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dQp dA
  have main := ((((dFm.mul dQp).mul dA).const_mul (f * (m + 1))⁻¹).sub
    (i1.const_mul (2 * (c ^ 2 * d) * p * (f ^ 2 * (m + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (f * (m + 1))⁻¹ * d ^ p))
  refine (main.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · have V0 : (1 + c ^ 2 * x ^ 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [vsplit' hdk]
    field_simp
    ring
  · have v0 : √(1 + c ^ 2 * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hV0
    have V0 : (1 + c ^ 2 * t ^ 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos hV0 _).ne'
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    have eF2 : (f * t) ^ (m + 2) = (f * t) ^ m * (f * t) * (f * t) := by
      rw [show m + 2 = m + 1 + 1 by ring, Real.rpow_add_one hfx0, eF1]
    have eQ : (d + c ^ 2 * d * t ^ 2) ^ p =
        (d + c ^ 2 * d * t ^ 2) ^ (p + -1) * (d + c ^ 2 * d * t ^ 2) := by
      rw [← Real.rpow_add_one hQ0]
      ring_nf
    have hdp : d ^ p = (d + c ^ 2 * d * t ^ 2) ^ p * ((1 + c ^ 2 * t ^ 2) ^ p)⁻¹ := by
      rw [vsplit' hdk]
      field_simp
    simp only [Pi.mul_apply]
    rw [eF2, eF1, half_pow hV0, hdp, eQ]
    generalize (1 + c ^ 2 * t ^ 2) ^ p = V at V0 ⊢
    generalize √(1 + c ^ 2 * t ^ 2) = v at v0 ⊢
    field_simp
    ring

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule21_fractional_real : CRule.HoldsF rule21 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hd : env "d" ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "e" = env "c" ^ 2 * env "d" := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hm : ∃ k : ℤ, env "m" = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨(env "c" ^ (env "m" + 1))⁻¹ * (√(env "d"))⁻¹, fun v => Real.arsinh (env "c" * v), fun v
      hF => ?_⟩
    dsimp only [rule21] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨k₁, k₂⟩, k₃, k₄⟩ := hF₀
    have hu : 0 < 1 + (env "c" * v) ^ 2 := by positivity
    have e : 1 + env "c" ^ 2 * v ^ 2 = 1 + (env "c" * v) ^ 2 := by ring
    have e₁ : env "d" + env "e" * v ^ 2 = env "d" * (1 + (env "c" * v) ^ 2) := by
      rw [show env "e" = env "c" ^ 2 * env "d" by linarith]
      ring
    have hv : v ≠ 0 := k₁.elim (fun h => h.ne') fun h => h.1
    rw [e₁] at k₃ k₄
    have hd' : 0 < env "d" := (mul_pos_iff_of_pos_right hu).1
      (lt_of_le_of_ne k₃ fun h => k₄ (by rw [← h, Real.sqrt_zero]))
    rw [e₁, Real.sinh_arsinh, RealRule.mul_int hm, Real.rpow_add_one hc, Real.sqrt_mul hd'.le]
    rw [Real.sqrt_mul hd'.le] at k₄
    have s := Real.sqrt_pos.2 hu
    have s₁ := Real.sqrt_pos.2 hd'
    have r := RealRule.rpow_ne (.inl hm) hc
    refine ⟨fun E hE hx => ?_, ⟨k₂, .inr ⟨mul_ne_zero hc hv, hm⟩⟩, _,
      (Real.hasStrictDerivAt_arsinh (env "c" * v)).comp v ((hasStrictDerivAt_id v).const_mul (env
        "c")), ?_, ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "m" (by decide) (by decide), e, e₁, Real.rpow_add_one hc, Real.sqrt_mul hd'.le]
      exact ⟨⟨⟨.inr ⟨hc, hm.imp' (· + 1) fun k h => by push_cast; rw [h]⟩, mul_ne_zero r hc⟩, hu.le,
        k₃, k₄⟩, by
        generalize √(1 + (env "c" * v) ^ 2) = S at s ⊢
        field_simp⟩
    · simp [hc, s.ne']
    · generalize √(1 + (env "c" * v) ^ 2) = S at s ⊢
      generalize (env "a" + env "b" * Real.arsinh (env "c" * v)) ^ env "n" = T
      field_simp

end

end OSR.Rubi.S7_1_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_1_4.rule1_real : OSR.Rubi.S7_1_4.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_4.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_1_4.rule1, OSR.Rubi.S7_1_4.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S7_1_4.rule1_nondegenerate_real

theorem OSR.Rubi.S7_1_4.rule20_listRule17_fractional_complex : OSR.Rubi.S7_1_4.rule20_listRule17.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_1_4.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S7_1_4.rule20_listRule17, OSR.Rubi.S7_1_4.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_1_4.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_1_4.rule20_listRule17_fractional_real : OSR.Rubi.S7_1_4.rule20_listRule17.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_1_4.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S7_1_4.rule20_listRule17, OSR.Rubi.S7_1_4.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_4.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S7_1_4.rule20_listRule17_real : OSR.Rubi.S7_1_4.rule20_listRule17.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_4.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S7_1_4.rule20_listRule17, OSR.Rubi.S7_1_4.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule20_listRule17])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_4.rule20_nondegenerate_real

theorem OSR.Rubi.S7_1_4.rule24_real : OSR.Rubi.S7_1_4.rule24.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_4.rule24_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_4.rule24, OSR.Rubi.S7_1_4.rule24_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_4.rule24])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S7_1_4.rule24])
      have h2 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule24])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule24])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule24])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h1
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.real] at h0 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_4.rule24_nondegenerate_real

theorem OSR.Rubi.S7_1_4.rule26_fractional_complex : OSR.Rubi.S7_1_4.rule26.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_1_4.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_4.rule26, OSR.Rubi.S7_1_4.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_4.rule26])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_1_4.rule26])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule26])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule26])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_1_4.rule26_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_1_4.rule26_fractional_real : OSR.Rubi.S7_1_4.rule26.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_1_4.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_4.rule26, OSR.Rubi.S7_1_4.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_4.rule26])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_1_4.rule26])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule26])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule26])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_4.rule26_nondegenerate_fractional_real

theorem OSR.Rubi.S7_1_4.rule26_real : OSR.Rubi.S7_1_4.rule26.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_4.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_4.rule26, OSR.Rubi.S7_1_4.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_4.rule26])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_1_4.rule26])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule26])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_1_4.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_4.rule26_nondegenerate_real

namespace OSR.Rubi.S7_1_4
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  simp only [show (1 + (c * x) ^ 2 : 𝕜) = 1 + c ^ 2 * x ^ 2 from by ring]
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination d * h)
  have hp1 := L.int_pow (v := d + c ^ 2 * d * x ^ 2) (e := (k1 : 𝕜)) (r := d ^ k1 * (c ^ 2 * x ^ 2 + 1) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow])
  have hp2 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : (c ^ 2 * x ^ 2 + 1) ^ (k1 - 1) = (c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := d + c ^ 2 * d * x ^ 2) (e := (k1 : 𝕜) + -1) (r := d ^ k1 * d⁻¹ * ((c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow, hz1, hz2])
  have hn2 : 1 + c ^ 2 * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hb1 : (1 + c ^ 2 * x ^ 2) ^ (k1 - 1) = (c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹ := by
    rw [show 1 + c ^ 2 * x ^ 2 = (c ^ 2 * x ^ 2 + 1) by ring, hz2]
  have hp4 := L.half_pow (v := 1 + c ^ 2 * x ^ 2) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (1 + c ^ 2 * x ^ 2) 2 * ((c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹)) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H6).1)) hn2)
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.int_pow (v := d + c ^ 2 * d * x ^ 2) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹ * ((c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow, hz1, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp4.1, ⟨hp5.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, hp2.1, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, fun _ => FnDeriv.arcsinh ic H6 rfl⟩, ?_⟩
  have hs1 := L.root_sq (1 + c ^ 2 * x ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H6).1))
  refine eq_of_relation ((-((c ^ 2 * x ^ 2 + 1) ^ k1 * d ^ k1 * b * c)) / (2 * (k1 : 𝕜) * I.root (1 + c ^ 2 * x ^ 2) 2 * (c ^ 2 * x ^ 2 + 1))) hs1 ?_
  have hx1 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.root (1 + c ^ 2 * x ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H6).1) hn2)
  have hn3 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize d ^ k1 = X1 at *
  generalize (c ^ 2 * x ^ 2 + 1) ^ k1 = X2 at *
  generalize I.root (1 + c ^ 2 * x ^ 2) 2 = X3 at *
  generalize I.fn .arcsinh (c * x) = X4 at *
  generalize eD1 : c ^ 2 * x ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_reduction Laws.real .real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_reduction Laws.complex .complex

end

end
end OSR.Rubi.S7_1_4
