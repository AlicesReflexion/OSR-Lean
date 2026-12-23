module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.ComplexArccosh
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_2_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_5

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "unpack" : tactic => `(tactic| first | tauto | grind)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])

theorem rule1_source_real : rule1_source.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule1_source.conditions rule1_source.body rule1_source.result rule1_source.integrals rule1_source.substs
  intro env guards t source
  have gi := guards _ (show rule1_source.conditions[0]! ∈ rule1_source.conditions by simp [rule1_source])
  have gp := guards _ (show rule1_source.conditions[1]! ∈ rule1_source.conditions by simp [rule1_source])
  normalise [rule1_source, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨k, hk⟩ := gi
  have kp : 0 < k := by
    rw [(intValue?_eq _ _).1 hk] at gp
    exact_mod_cast gp
  have kn : ¬ k < 0 := by omega
  have domain : ∀ᶠ v in 𝓝 t, 1 ≤ env "c" * v := by
    filter_upwards [source] with v hv
    normalise [rule1_source, Defined, eval, Interp.real, hk, kn] at hv
    unpack
  have interior := Toolkit.one_lt_mul_of_eventually_one_le domain
  have c0 : env "c" ≠ 0 := by intro hz; norm_num [hz] at interior
  have t0 : t ≠ 0 := by intro hz; norm_num [hz] at interior
  have cut : 0 < (env "c"*t)^2-1 := by nlinarith [sq_nonneg (env "c"*t-1)]
  have root0 := (Real.sqrt_pos.2 cut).ne'
  have sq := Real.sq_sqrt cut.le
  have ch := Real.cosh_arcosh interior.le
  have sh := Real.sinh_arcosh interior.le
  have nearSinh : ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), Real.sinh u ≠ 0 :=
    Real.continuous_sinh.continuousAt.eventually_ne (by rw [sh]; exact root0)
  have dn : env "d" + env "e" * t ≠ 0 := by
    have ht := source.self_of_nhds
    normalise [rule1_source, Defined, eval, Interp.real, hk, kn] at ht
    unpack
  have rn : env "c" * env "d" + env "e" * Real.cosh (Real.arcosh (env "c" * t)) ≠ 0 := by
    rw [ch, show env "c" * env "d" + env "e" * (env "c" * t) =
       env "c" * (env "d" + env "e" * t) by ring]
    exact mul_ne_zero c0 dn
  have residual : ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), env "c"*env "d" + env "e"*Real.cosh u ≠ 0 :=
    (show Continuous (fun u : ℝ => env "c"*env "d" + env "e"*Real.cosh u) by fun_prop).continuousAt.eventually_ne rn
  have hg := (Real.hasDerivAt_arcosh interior).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rule1_source, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [domain] with v hv
      normalise [rule1_source, Defined, eval, Interp.real, hv]
    · change ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), _
      filter_upwards [residual] with u hu
      normalise [rule1_source, Defined, eval, Interp.real, hk, kn, hu, (Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rule1_source.integrals[0]! ∈ rule1_source.integrals by simp [rule1_source])
    normalise [rule1_source, substAt, eval, Interp.real, hk] at h
    constructor
    · apply Filter.Eventually.of_forall
      intro v
      normalise [rule1_source, substAt, substEnv, Defined, eval, Interp.real, c0]
    · have hcomp := h.comp t hg
      normalise [rule1_source, substEnv, substAt, eval, Interp.real, hk]
      apply (hcomp).congr_deriv
      simplifyOnly [Function.comp_apply,id_eq,one_mul,mul_one,Fn.csch,Fn.coth,Real.tanh_eq_sinh_div_cosh, sh, ch, one_div, inv_div, div_eq_mul_inv, inv_inv]
      rw [ch] at rn
      generalize hZ : (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = Z
      generalize hR : Real.sqrt ((env "c"*t)^2-1) = R at sq root0 ⊢
      field_simp [dn, root0, rn, c0]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option linter.unusedSimpArgs false

theorem rule20_real : rule20.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs
  intro env gs t source
  have gE1 := gs _ (show rule20.conditions[0]! ∈ rule20.conditions by simp [rule20,rule20])
  norm_num [rule20,Defined,eval,Interp.real,Cond.Holds] at gE1
  have gE2 := gs _ (show rule20.conditions[1]! ∈ rule20.conditions by simp [rule20,rule20])
  norm_num [rule20,Defined,eval,Interp.real,Cond.Holds] at gE2
  have gM := gs _ (show rule20.conditions[2]! ∈ rule20.conditions by simp [rule20,rule20])
  norm_num [rule20,Defined,eval,Interp.real,Cond.Holds] at gM
  have gD1 := gs _ (show rule20.conditions[3]! ∈ rule20.conditions by simp [rule20,rule20])
  norm_num [rule20,Defined,eval,Interp.real,Cond.Holds] at gD1
  have gD2 := gs _ (show rule20.conditions[4]! ∈ rule20.conditions by simp [rule20,rule20])
  norm_num [rule20,Defined,eval,Interp.real,Cond.Holds] at gD2
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rule20,Defined,eval,Interp.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [rule20,Defined,eval,Interp.real,hm,hn] at hs
  have L : 0 < env "d1"+env "e1"*t := by
    apply Real.sqrt_pos.mp
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (by tauto))
  have R : 0 < env "d2"+env "e2"*t := by
    apply Real.sqrt_pos.mp
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (by tauto))
  have e1 : env "e1"=env "c"*env "d1" := by linarith
  have e2 : env "e2"= -(env "c"*env "d2") := by linarith
  have bound : 1 < env "c"*t := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg gD2.le (sub_nonneg.mpr h)
    rw [e2] at R
    nlinarith only [R,this]
  have hc : env "c" ≠ 0 := by intro z;norm_num [z] at bound
  have dp : 0 < (env "c"*t)^2-1 := by nlinarith [mul_pos (by linarith : 0<env "c"*t-1) (by linarith : 0<env "c"*t+1)]
  have gD : 0 < (-(env "d1"*env "d2")) := neg_pos.mpr (mul_neg_of_pos_of_neg gD1 gD2)
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.cosh (Real.arcosh (env "c"*t)) = env "c"*t := Real.cosh_arcosh bound.le
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := Toolkit.powerDomain (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arcosh (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := Toolkit.powerDomain (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.cosh u) (y:=Real.arcosh (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d1"+env "e1"*t)*Real.sqrt (env "d2"+env "e2"*t) =
      Real.sqrt (-(env "d1"*env "d2")) * Real.sqrt ((env "c"*t)^2-1) := by
    rw [←Real.sqrt_mul L.le,←Real.sqrt_mul gD.le]
    congr 1;rw [e1,e2];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arcosh (show env "c"*t ∈ Set.Ioi 1 from bound)).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule20,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule20,Defined,eval,Interp.real,hm,hn] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (Real.arcosh (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [rule20,Defined,eval,Interp.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [rule20,Defined,eval,Interp.real,substEnv,hm,m1,gD.le,rootD,scaleNZ,hc,(mul_neg_of_pos_of_neg gD1 gD2).le]
  · have slope := slopes _ (show rule20.integrals[0]! ∈ rule20.integrals by simp [rule20])
    norm_num [rule20,Defined,eval,Interp.real,substEnv,substAt,hm,hn,m1] at slope ⊢
    have derivative := (slope.comp t curve).const_mul (((Real.sqrt (-(env "d1"*env "d2")))⁻¹*(env "c"^(m+1))⁻¹))
    apply derivative.congr_deriv
    rw [← mul_inv_rev (Real.sqrt (env "d1"+env "e1"*t)) (Real.sqrt (env "d2"+env "e2"*t))]
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_5_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_7_2_5_r2_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 11970
  description := "RUBI 7.2.5 #2"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:2" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n.m#2"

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

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hW : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨he, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body →
      (j < 0 → env "d" + env "e" * w ≠ 0) ∧ 1 ≤ env "c" * w := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0] at h
    refine ⟨?_, ?_⟩
    · tauto
    · tauto
  have hd0 := (hD t hF.self_of_nhds).1
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (hF.mono fun w hw => (hD w hw).2)
  have hnear1 : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    ((continuous_const.mul continuous_id).continuousAt (x := t)).eventually (Ioi_mem_nhds hct)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF, hnear1] with w hw hw1
    have hdw := (hD w hw).1
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    have hS1 : 0 < 1 + env "c" * w := by linarith
    have hS2 : 0 < -1 + env "c" * w := by linarith
    simp [Defined, eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1, hS1.le, hS2.le, hS1.ne',
      hS2.ne', hw1.le]
    tauto
  · filter_upwards [hF] with w hw
    have hdw := (hD w hw).1
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, he, hm1, hk0,
      (hD w hw).2]
    tauto
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (-1 + env "c" * t) * Real.sqrt (1 + env "c" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ k * (env "e" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "n" * (env "e" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        (env "d" + env "e" * t) ^ j * (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k := by
      simp [rule2_nondegenerate, eval, Interp.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arcosh_const_mul hct).const_mul (env "b")).const_add (env "a")
    have hor : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t (Toolkit.hasDerivAt_real_linear (env "d") (env "e") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "n" := hp.symm
    rw [hjr, hkr]
    have hS1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hS2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = R1
    generalize (env "d" + env "e" * t) ^ j = P
    generalize (env "d" + env "e" * t) ^ (j + 1) = P1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.2.5 #11: moving a square root out of a half-integer power. -/
theorem rule17_fractional_real : rule17.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule17.conditions
    rule17.body rule17.result
      rule17.integrals
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨⟨h1, h2⟩, h5⟩, h3, h4⟩ := hF
  obtain ⟨-, -, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d1 + e1 * x := h2.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  have hv : ∀ᶠ x in 𝓝 t, 0 < d2 + e2 * x := h5.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  refine ⟨⟨⟨⟨hu.mono fun x h => h.le, hv.mono fun x h => h.le⟩, h3, h4⟩,
    ⟨h1, hu.mono fun x h => Or.inl h⟩, hv.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  rw [Toolkit.half_down p hu.self_of_nhds]
  rw [Toolkit.half_down p hv.self_of_nhds]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.5 #2: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi725r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result
      rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := chc.mul_near ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∧ ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (-1 + c * x) 2 * I.root (1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    have hbbs50 := K.ne_of_closed_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arccosh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccosh (c * t)) n / (a + b * I.fn Op1.arccosh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi725r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    OrdCalc.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi725r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.5 #3: rewriting as the same integral. -/
theorem rubi725r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions
      rule3.body rule3.result
      rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rubi725r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rubi725r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 7.2.5 #9: rewriting as another integral. -/
theorem rubi725r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, he2, hi1, ho1, hi2, ho2, ho3, hi3, ho4, -, -, -, -⟩ := hcs
  have hv1 : e1 = -(-(c * d1)) := by linear_combination he1
  subst hv1
  clear he1
  have hv2 : e2 = -(c * d2) := by linear_combination he2
  subst hv2
  clear he2
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have ho31n := oc.ne _ _ (oc.trans _ _ _ ho3 ho1)
  have ho32n := oc.ne _ _ (oc.trans _ _ _ ho3 ho2)
  have ho34n := oc.ne _ _ (oc.trans _ _ _ ho3 ho4)
  have ho4n := oc.ne _ _ ho4
  have hbdn := chc.mul_near ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne hbdr5.self_of_nhds (K.ne_of_closed_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_of_closed_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne hbdr7.self_of_nhds (K.ne_of_closed_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_of_closed_neg_one hbds7.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdr5 hbds5 hbdr7 hbds7 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize P.pow (d1 + (-(-(c * d1))) * t) p = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W3 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f + g * t) m = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d1 + (-(-(c * d1))) * t = z2 at *
  generalize hz3 : d2 + (-(c * d2)) * t = z3 at *
  generalize hz5 : a + b * z1 = z5 at *
  field_simp

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi725r9_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real OrdCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi725r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.5 #19: rewriting as another integral. -/
theorem rubi725r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions
      rule26.body rule26.result
      rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hi1 := hcs
  have hbcn := chc.mul_near ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_of_closed_neg_one hbcs6.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rule26_fractional_real : rule26.HoldsF .real :=
  rubi725r19_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  rubi725r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `arcosh (c x)` has derivative `c / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem arcosh_d {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

/-- 7.2.5 #4, the substitution `x = cosh(u) / c` for an integer `m > 0`: at `u = arcosh(c x)`,
`cosh u = c x` and `sinh u = √(-1 + c x) √(1 + c x)`. -/
theorem rule4_fractional_real : rule4.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivSubstHoldsF Interp.real PowerExt.real "x" rule4.conditions
    rule4.body rule4.result
      rule4.integrals rule4.substs
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl : m = k := (Interp.real.toInt?_eq _ _).1 hk
  obtain ⟨hD, hC, hA⟩ := hF
  have ht := Toolkit.one_lt_mul_of_eventually_one_le hC
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  have hD0 : d + e * t ≠ 0 := by
    rcases hD.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hch : Interp.real.fn .cosh (Real.arcosh (c * t)) = c * t :=
    CoshValues.real.cosh_arccosh _ ht.le
  have hsh : Interp.real.fn .sinh (Real.arcosh (c * t)) = √(-1 + c * t) * √(1 + c * t) :=
    CoshValues.real.sinh_arccosh _ ht.le
  have hcf : Interp.real.fn .cosh = Real.cosh := rfl
  have hu1 : ∀ᶠ x in 𝓝 (Real.arcosh (c * t)), 0 < a + b * x ∨ a + b * x ≠ 0 ∧ ∃ j : ℤ, n = ↑j := by
    have hc1 : ContinuousAt (fun x : ℝ => a + b * x) (Real.arcosh (c * t)) := by fun_prop
    rcases hA.self_of_nhds with h | h
    · exact (hc1.eventually (lt_mem_nhds h)).mono fun x hx => Or.inl hx
    · exact (hc1.eventually_ne h.1).mono fun x hx => Or.inr ⟨hx, h.2⟩
  have hu2 : ∀ᶠ x in 𝓝 (Real.arcosh (c * t)), 0 < c * d + e * Interp.real.fn .cosh x ∨
      c * d + e * Interp.real.fn .cosh x ≠ 0 ∧ ∃ j : ℤ, (k : ℝ) = ↑j := by
    have hc1 : ContinuousAt (fun x : ℝ => c * d + e * Real.cosh x) (Real.arcosh (c * t)) := by
      fun_prop
    have h0 : c * d + e * Real.cosh (Real.arcosh (c * t)) ≠ 0 := by
      rw [← hcf, hch, show c * d + e * (c * t) = c * (d + e * t) by ring]
      exact mul_ne_zero hc hD0
    exact (hc1.eventually_ne h0).mono fun x hx => Or.inr ⟨hx, k, rfl⟩
  have hck : c ^ ((k : ℝ) + 1) = c ^ (k : ℝ) * c := Real.rpow_add_one hc _
  refine ⟨⟨hC, ⟨hu1, Filter.Eventually.of_forall fun x => by simp [Interp.real]⟩,
    Filter.Eventually.of_forall fun x => by simp [Interp.real], hu2⟩, fun Φ i1 => ⟨?_, ?_⟩⟩
  · refine ⟨Or.inr ⟨hc, k + 1, by push_cast; ring⟩, Or.inl ?_⟩
    rw [hck, Real.rpow_intCast]
    exact mul_ne_zero (zpow_ne_zero _ hc) hc
  refine ((i1.comp t (arcosh_d ht)).const_mul _).congr_deriv ?_
  rw [hch, hsh, hck, show c * d + e * (c * t) = c * (d + e * t) by ring, Real.rpow_intCast,
    Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
  have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
  have z0 : c ^ k ≠ 0 := zpow_ne_zero _ hc
  field_simp

end

end OSR.Rubi.S7_2_5

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_2_5.rule2_fractional_real : OSR.Rubi.S7_2_5.rule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_2_5.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_5.rule2, OSR.Rubi.S7_2_5.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_2_5.rule2])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_2_5.rule2])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_2_5.rule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_5.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S7_2_5.rule2_real : OSR.Rubi.S7_2_5.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_5.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_5.rule2, OSR.Rubi.S7_2_5.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_2_5.rule2])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_2_5.rule2])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_2_5.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_5.rule2_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule21_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p,
      env "d2" = d2, env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, Hg1, -, ⟨k3, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6, H7,
      H8⟩ := hc
  obtain rfl : p = (k2 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12, H13⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k2 H10 (by ring)
  have hz1 : d1 ^ (k2 - 1) = d1 ^ k2
      * d1⁻¹ := zpow_shift (n := k2) (L.root_of_pos _ Hg1).2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d1 * h)
  have hz2 : (c * x + 1) ^ (k2 - 1) = (c * x + 1) ^ k2 * (c
      * x + 1)⁻¹ := zpow_shift (n := k2) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (d1 + (c * d1) * x) ^ (k2 - 1) = d1 ^ k2 * d1⁻¹ * ((c * x + 1) ^ k2 * (c
      * x + 1)⁻¹) := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow, hz1, hz2]
  have hp2 := L.half_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * d1⁻¹ * ((c * x + 1) ^ k2 * (c * x + 1)⁻¹))) (k2 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k2 H11 (by ring)
  have hz3 : (-1 : 𝕜) ^ (k2 - 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜)⁻¹ := zpow_shift (n := k2) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : d2 ≠ 0 := fun h => H6 (by linear_combination -c * h)
  have hz4 : d2 ^ (k2 - 1) = d2 ^ k2
      * d2⁻¹ := zpow_shift (n := k2) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn3 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination -d2 * h)
  have hz5 : (c * x - 1) ^ (k2 - 1) = (c * x - 1) ^ k2 * (c
      * x - 1)⁻¹ := zpow_shift (n := k2) hn3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (d2 + (-(c * d2)) * x) ^ (k2 - 1) = (-1 : 𝕜) ^ k2 * (-1 : 𝕜)⁻¹ * (d2 ^ k2 * d2⁻¹)
      * ((c * x - 1) ^ k2 * (c * x - 1)⁻¹) := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow, hz3,
        hz4, hz5]
  have hp3 := L.half_pow (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * (-1 : 𝕜)⁻¹ * (d2 ^ k2 * d2⁻¹) * ((c * x - 1) ^ k2 * (c * x - 1)⁻¹))) (k2 - 1) H11
      (by push_cast; ring) (by rw [hb2])
  have hn4 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp4 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp5 := L.int_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := d1 ^ k2
      * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp6 := L.int_pow (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn5 : I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := by
    rw [show I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2)) * x) 2 = I.root (d2 + (-(c
        * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne hr2 (L.pow.ne_zero _ _ H11))) ((L.root_ne hr1 (L.pow.ne_zero _ _ H10)))
  refine ⟨⟨⟨⟨H12, hp4.1⟩, ⟨hr1, hr2⟩, hn5⟩, ⟨hp1.1, hp5.1⟩, hp6.1⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k2 with hsg | hsg
  · rw [hsg]
    have hq_1 : I.root (d2 + (-(c * d2)) * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + (c * d1) * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hn6 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn7 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn9 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hx3 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        ((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2
            * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d1 + (c * d1) * x) 2 / (d1 * d2
            * I.root (d2 + (-(c * d2)) * x) 2 * (c * x - 1) * (c * x + 1)))
            * hq_1 + (-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c
            * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1) / (d1 * I.root (d2 + (-(c
            * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 * (c * x + 1))) * hq_2
  · rw [hsg]
    have hq_1 : I.root (d2 + (-(c * d2)) * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + (c * d1) * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hn6 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn7 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn9 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hx3 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        (-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2
            * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d1 + (c * d1) * x) 2 / (d1 * d2
            * I.root (d2 + (-(c * d2)) * x) 2 * (c * x - 1) * (c * x + 1))))
            * hq_1 + (-(-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c
            * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1) / (d1 * I.root (d2 + (-(c
            * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 * (c * x + 1)))) * hq_2

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_linear Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction_near (derivative% rule16) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "d2" = d2,
      env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Ho1, Hg1, Ho2, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccosh (c * x) * b) ^ (k2 + 1) = (a + I.fn .arccosh (c * x) * b) ^ k2
      * (a + I.fn .arccosh (c * x)
      * b) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.fn .arccosh (c * x) * b) ^ k2
      * (a + I.fn .arccosh (c * x) * b)) (k2 + 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, hz1])
  have hz2 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hp5 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.fn .arccosh (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp6 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : d2 ≠ 0 := fun h => H4 (by linear_combination -c * h)
  have hn3 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)) (hn2)
  have hn4 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root (-1 * d1 * d2) 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * ((k2 : 𝕜) + 1) = b * c * I.root (-1 * d1 * d2) 2
        * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1) hn3)))
        (hn4)
  have hn6 : -1 + c * x ≠ 0 := arccosh_affine hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.2.1) H6 (by ring)
  refine ⟨⟨hp6.1, H10, hp3.1⟩, ⟨⟨⟨⟨hp1.1, H10, hp3.1⟩, (Eq.mp (congrArg (I.rootDefined · 2)
      (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1), hn5⟩, (Eq.mp (congrArg
      (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1), hn5⟩,
      ⟨fun _ => FnDeriv.arccosh hc H10 hn6 rfl, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_split S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg1 Ho2 (hc.root _ H10).2.1 (hc.root _ H10).1 ((L.root_ne (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1) ((hc.root _ H10).2.2)))
              ((L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).1) hn6))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_relation ((-((a + I.fn .arccosh (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root (d2 + (-(c * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2)) / I.root (-1 * d1
      * d2) 2) hq3 ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_relation ((-((a + I.fn .arccosh (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root (d2 + (-(c * d2)) * x) 2 ^ 2)) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2
      * I.root (-1 + c * x) 2)) hs1 ?_
  have hs2 := L.root_sq _ H9
  refine eq_of_relation ((-((a + I.fn .arccosh (c * x) * b) ^ k2 * (f + g * x) ^ k1 * d1 * (c
      * x + 1))) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c * x) 2)) hs2 ?_
  have hx1 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho2).2).1) hn3)
  have hx2 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1)
          ((hc.root _ H10).2.2))
  have hx3 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H10).1) hn6)
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn9 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.root (-1 + c * x) 2 = X6 at *
  generalize I.root (1 + c * x) 2 = X7 at *
  generalize I.root (-1 * d1 * d2) 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real .real .real .real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
    rule16_reduction Laws.complex .complex .complex .complex

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction_near (derivative% rule18) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p,
      env "d2" = d2, env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, Ho2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5,
      H6, H7⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H9 (by push_cast; ring)
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination d1 * h)
  have hb1 : (d1 + (c * d1) * x) ^ k2 = d1 ^ k2 * (c * x + 1) ^ k2 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow]
  have hp2 := L.half_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * (c * x + 1) ^ k2)) k2 H9
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn2 : d2 ≠ 0 := fun h => H5 (by linear_combination -c * h)
  have hn3 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -d2 * h)
  have hb2 : (d2 + (-(c * d2)) * x) ^ k2 = (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2 := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow]
  have hp3 := L.half_pow (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * d2 ^ k2 * (c * x - 1) ^ k2)) k2 H10
      (by ring) (by rw [hb2])
  have hn4 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp4 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hz1 : d1 ^ (k2 + 1) = d1 ^ k2
      * d1 := zpow_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : (c * x + 1) ^ (k2 + 1) = (c * x + 1) ^ k2 * (c
      * x + 1) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := d1 ^ k2
      * d1 * ((c * x + 1) ^ k2 * (c * x + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow, hz1, hz2])
  have hz3 : (-1 : 𝕜) ^ (k2 + 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜) := zpow_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz4 : d2 ^ (k2 + 1) = d2 ^ k2
      * d2 := zpow_shift (n := k2) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz5 : (c * x - 1) ^ (k2 + 1) = (c * x - 1) ^ k2 * (c
      * x - 1) := zpow_shift (n := k2) hn3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * (-1 : 𝕜) * (d2 ^ k2 * d2) * ((c * x - 1) ^ k2 * (c
      * x - 1))) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow, hz3,
          hz4, hz5])
  have hz6 : (a + I.fn .arccosh (c * x) * b) ^ (k3 + 1) = (a + I.fn .arccosh (c * x) * b) ^ k3
      * (a + I.fn .arccosh (c * x)
      * b) := zpow_shift (n := k3) hn4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arccosh (c * x) * b) ^ k3
      * (a + I.fn .arccosh (c * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, hz6])
  have hz7 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz7)
  have hp9 := L.int_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := d1 ^ k2 * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp10 := L.int_pow (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  have hp11 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arccosh (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp12 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1
      * (f + g * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz7)
  have hp13 := L.int_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := d1 ^ k2 * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp14 := L.int_pow (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2, hp14.2]
  have hn5 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg2).2)) (hn2)
  have hn6 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn7 : b * c * I.root (-1 * d1 * d2) 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * ((k3 : 𝕜) + 1) = b * c * I.root (-1 * d1 * d2) 2
        * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H7)) ((L.root_ne (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho2).2).1) hn5)))
        (hn6)
  have hn8 : -1 + c * x ≠ 0 := arccosh_affine hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.2.1) H7 (by ring)
  refine ⟨⟨⟨hp12.1, H11, hp7.1⟩, hp13.1, hp14.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp5.1⟩, hp6.1⟩, H11, hp7.1⟩,
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho2).2).1), hn7⟩, (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho2).2).1), hn7⟩,
          ⟨fun _ => FnDeriv.arccosh hc H11 hn8 rfl, fun h => absurd h (by decide)⟩,
          fun h => absurd h (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_split S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg2 Ho2 (hc.root _ H11).2.1 (hc.root _ H11).1 ((L.root_ne (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H11).2.1) ((hc.root _ H11).2.2)))
              ((L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H11).1) hn8))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_relation ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccosh (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d2 + (-(c
      * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2)) / I.root (-1 * d1 * d2) 2) hq3 ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccosh (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d2 + (-(c
      * d2)) * x) 2 ^ 2)) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c
      * x) 2)) hs1 ?_
  have hs2 := L.root_sq _ hr2
  refine eq_of_relation ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccosh (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1 * d1 * (c
      * x + 1))) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c * x) 2)) hs2 ?_
  have hx1 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho2).2).1) hn5)
  have hx2 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H11).2.1)
          ((hc.root _ H11).2.2))
  have hx3 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H11).1) hn8)
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn11 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X3 at *
  generalize d1 ^ k2 = X4 at *
  generalize (c * x + 1) ^ k2 = X5 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X6 at *
  generalize (-1 : 𝕜) ^ k2 = X7 at *
  generalize d2 ^ k2 = X8 at *
  generalize (c * x - 1) ^ k2 = X9 at *
  generalize (a + X1 * b) ^ k3 = X10 at *
  generalize I.root (-1 + c * x) 2 = X11 at *
  generalize I.root (1 + c * x) 2 = X12 at *
  generalize I.root (-1 * d1 * d2) 2 = X13 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_reduction Laws.real .real .real .real

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
    rule18_reduction Laws.complex .complex .complex .complex

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction_near (derivative% rule19) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d1" = d1, env "e1" = e1, env "d2" = d2, env "e2" = e2 at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arccosh (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arccosh (c * x)) n * (a + b * I.fn .arccosh (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arccosh (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arccosh (c * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : d2 ≠ 0 := fun h => H6 (by linear_combination -c * h)
  have hn2 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg2).2)) (hn1)
  have hn3 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : b * c * I.root (-1 * d1 * d2) 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * (n + 1) = b * c * I.root (-1 * d1 * d2) 2
        * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1) hn2)))
        (hn3)
  have hn5 : -1 + c * x ≠ 0 := arccosh_affine hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H8, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp2.1⟩, (Eq.mp (congrArg (I.rootDefined · 2)
      (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1), hn4⟩, (Eq.mp (congrArg
      (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1), hn4⟩,
      ⟨fun _ => FnDeriv.arccosh hc H8 hn5 rfl, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_split S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg2 Ho1 (hc.root _ H8).2.1 (hc.root _ H8).1 ((L.root_ne (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H8).2.1) ((hc.root _ H8).2.2))) ((L.root_ne
              (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H8).1) hn5))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_relation ((-(P.pow (a + b * I.fn .arccosh (c * x)) n * (f + g
      * x) ^ k1)) / (I.root (d2 + (-(c * d2)) * x) 2 * I.root (-1 * d1 * d2) 2 * I.root (d1 + (c
      * d1) * x) 2)) hq3 ?_
  have hn8 : c * x - 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn9 : d2 + (-(c * d2)) * x ≠ 0 := by
    rw [show d2 + (-(c * d2)) * x = (-1) * d2 * (c * x - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn8)
  have hx1 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne H11 hn9)
  have hx2 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho1).2).1) hn2)
  have hn10 : c * x + 1 ≠ 0 := fun h => (hc.root _ H8).2.2 (by linear_combination h)
  have hn11 : d1 + (c * d1) * x ≠ 0 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring]
    exact mul_ne_zero ((L.root_of_pos _ Hg2).2) (hn10)
  have hx3 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne H10 hn11)
  have hx4 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H8).2.1)
          ((hc.root _ H8).2.2))
  have hx5 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H8).1) hn5)
  have hx6 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn12 : n + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.root (-1 + c * x) 2 = X6 at *
  generalize I.root (1 + c * x) 2 = X7 at *
  generalize I.root (-1 * d1 * d2) 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real .real .real .real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
    rule19_reduction Laws.complex .complex .complex .complex

theorem rule23_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (lc : LogCalc I) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.reduction_near (derivative% rule23) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d1" = d1, env "e1" = e1, env "d2" = d2, env "e2" = e2 at *
  obtain ⟨hq1, hq2, Hg1, Ho1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hn1 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccosh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arccosh (c * x) * b) ^ k1
      * (a + I.fn .arccosh (c * x)
      * b) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arccosh (c * x) * b) ^ k1
      * (a + I.fn .arccosh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arccosh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : d2 ≠ 0 := fun h => H7 (by linear_combination -c * h)
  have hn3 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)) (hn2)
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root (-1 * d1 * d2) 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * ((k1 : 𝕜) + 1) = b * c * I.root (-1 * d1 * d2) 2
        * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho1).2).1) hn3)))
        (hn4)
  have hn6 : -1 + c * x ≠ 0 := arccosh_affine hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H10, hp2.1⟩, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨⟨H8, H9⟩, H10, hp2.1⟩,
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho1).2).1), hn5⟩, (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho1).2).1), hn5⟩,
          ⟨⟨fun _ => FnDeriv.ln lc H9 rfl, fun _ => FnDeriv.arccosh hc H10 hn6 rfl⟩,
          fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_split S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg1 Ho1 (hc.root _ H10).2.1 (hc.root _ H10).1 ((L.root_ne (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1) ((hc.root _ H10).2.2)))
              ((L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).1) hn6))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_relation ((-((a + I.fn .arccosh (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m))) / (I.root (d2 + (-(c * d2)) * x) 2 * I.root (-1 * d1 * d2) 2 * I.root (d1 + (c
      * d1) * x) 2)) hq3 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H8)
  have hn9 : c * x - 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn10 : d2 + (-(c * d2)) * x ≠ 0 := by
    rw [show d2 + (-(c * d2)) * x = (-1) * d2 * (c * x - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn9)
  have hx2 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne H13 hn10)
  have hx3 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho1).2).1) hn3)
  have hn11 : c * x + 1 ≠ 0 := fun h => (hc.root _ H10).2.2 (by linear_combination h)
  have hn12 : d1 + (c * d1) * x ≠ 0 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring]
    exact mul_ne_zero ((L.root_of_pos _ Hg1).2) (hn11)
  have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne H12 hn12)
  have hx5 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1)
          ((hc.root _ H10).2.2))
  have hx6 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H10).1) hn6)
  have hx7 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn13 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.ln (h₀ * X2) = X6 at *
  generalize I.root (-1 + c * x) 2 = X7 at *
  generalize I.root (1 + c * x) 2 = X8 at *
  generalize I.root (-1 * d1 * d2) 2 = X9 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ =>
    rule23_reduction (Laws.realWith E) (OrderLaws.realWith E) (ScaleLaws.realWith E)
      (LogCalc.realWith E) (CoshCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule23.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule23_reduction (Laws.offLog E) (OrderLaws.offLog E) (ScaleLaws.offLog E) (LogCalc.offLog E)
        (CoshCalc.offLog E)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_fractional_real : CRule.HoldsF rule20 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq₁ := (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    simp [CondF, evalF, DefinedF] at hq₁
    have hq₂ := (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    simp [CondF, evalF, DefinedF] at hq₂
    have hm : ∃ k : ℤ, (env "m") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    have hd₁ := (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    simp [CondF, evalF, DefinedF, Interp.real] at hd₁
    have hd₂ := (H₀ _ (List.mem_of_getElem? (i := 4) rfl))
    simp [CondF, evalF, DefinedF, Interp.real] at hd₂
    refine ⟨((env "c") ^ ((env "m") + 1) * √(-(env "d1") * (env "d2")))⁻¹, fun v => Real.arcosh
        ((env "c") * v), fun v hF => ?_⟩
    dsimp only [rule20] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_root,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨k₁, k₂, k₄⟩, ⟨k₃, k₅⟩, k₆⟩ := hF₀
    have hc : (env "c") ≠ 0 := fun h => by rw [h, zero_mul] at k₂; linarith
    have w₁ := RealRule.above hc (hF.mono fun w h => h.1.2.1)
    have hu : 0 < ((env "c") * v) ^ 2 - 1 := by nlinarith
    have u₁ : 0 < 1 + (env "c") * v := by linarith
    have u₂ : 0 < -1 + (env "c") * v := by linarith
    have hd : 0 < -(env "d1") * (env "d2") := by nlinarith
    have e : √((env "d1") + (env "e1") * v) * √((env "d2") + (env "e2") * v) = √(-(env "d1") *
        (env "d2")) * √(((env "c") * v) ^ 2 - 1) := by
      rw [← Real.sqrt_mul k₃, ← Real.sqrt_mul hd.le]
      congr 1
      rw [show (env "e1") = (env "c") * (env "d1") by
          linarith, show (env "e2") = -((env "c") * (env "d2")) by linarith]
      ring
    have e₁ : (env "c") * (env "f") + (env "g") * ((env "c") * v) = (env "c") * ((env "f") +
        (env "g") * v) := by ring
    have hf : (env "f") + (env "g") * v ≠ 0 := k₁.elim (fun h => h.ne') fun h => h.1
    rw [e, Real.cosh_arcosh w₁.le, e₁, RealRule.mul_int hm, Real.rpow_add_one hc]
    have s := Real.sqrt_pos.2 hu
    have s₁ := Real.sqrt_pos.2 hd
    have r := RealRule.rpow_ne (.inl hm) hc
    refine ⟨w₁.le, fun E hE hx => ?_, ⟨k₄, .inr ⟨mul_ne_zero hc hf, hm⟩⟩, _,
      (Real.hasStrictDerivAt_arcosh w₁).comp v ((hasStrictDerivAt_id v).const_mul (env "c")), ?_,
          ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "d1" (by decide) (by decide), hE "d2" (by decide)
        (by decide), hE "m" (by decide) (by decide), neg_one_mul, Real.rpow_add_one hc]
      exact ⟨⟨⟨.inr ⟨hc, hm.imp' (· + 1) fun k h => by push_cast; rw [h]⟩, hd.le⟩,
        mul_ne_zero (mul_ne_zero r hc) s₁.ne'⟩, rfl⟩
    · simp [hc, s.ne']
    · generalize √(((env "c") * v) ^ 2 - 1) = S at s ⊢
      generalize √(-(env "d1") * (env "d2")) = S' at s₁ ⊢
      generalize ((env "a") + (env "b") * Real.arcosh ((env "c") * v)) ^ (env "n") = T
      field_simp

end

end OSR.Rubi.S7_2_5
