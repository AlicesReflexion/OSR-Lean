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
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.FractionalPower.ComplexArccosh
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_2.Lemmas
public import OSR.Rubi.C7.S7_2_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec242
public import OSR.Toolkit.LocalSimp.Lp37InverseCosh
public import OSR.Toolkit.LocalSimp.Lp46HyperAffine
public import OSR.Toolkit.Lp46HyperAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4_7StatedCounterexamplesMore
public import OSR.Toolkit.Section5_7StatedHalf

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_5

section
attribute [local simp] _root_.OSR.Toolkit.lp37InverseCosh_readTwo _root_.OSR.Toolkit.lp37InverseCosh_readMinusOne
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
  have interior := S7_2.strictInterior domain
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
attribute [local simp] _root_.OSR.Toolkit.lp46HyperAffine_iN _root_.OSR.Toolkit.lp46HyperAffine_i2 _root_.OSR.Toolkit.lp46HyperAffine_i1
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

/-- counterexample: at c = -3, n = 4 and the other metavariables 0 the conditions hold and the integrand is defined near x = -1, but the result is not defined at x = -1 (Lean theorem rubi725r2_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule2_counterexample_real : ¬ rule2.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule2.conditions rule2.body rule2.result rule2.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "c" then (-3 : ℝ) else if s = "n" then (4 : ℝ) else 0) (-1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) - 1/16 < -1 by norm_num) (show (-1 : ℝ) < -1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule2.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then (-3 : ℝ) else if s = "n" then (4 : ℝ) else 0) "x" (-1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule2, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = -3, c = -1, d1 = 1/2, d2 = -1/2, e1 = -1/2, e2 = -1/2, f = 4, g = 3, h = 4, n = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = -2, but the result is not defined at x = -2 (Lean theorem rubi725r17_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule23_counterexample_real : ¬ rule23.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule23.conditions rule23.body rule23.result rule23.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (-3 : ℝ) else if s = "c" then (-1 : ℝ) else if s = "d1" then ((1 : ℝ) / 2) else if s = "d2" then ((-1 : ℝ) / 2) else if s = "e1" then ((-1 : ℝ) / 2) else if s = "e2" then ((-1 : ℝ) / 2) else if s = "f" then (4 : ℝ) else if s = "g" then (3 : ℝ) else if s = "h" then (4 : ℝ) else if s = "n" then (2 : ℝ) else 0) (-2 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule23, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (-2 : ℝ) - 1/16 < -2 by norm_num) (show (-2 : ℝ) < -2 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule23, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule23.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (-3 : ℝ) else if s = "c" then (-1 : ℝ) else if s = "d1" then ((1 : ℝ) / 2) else if s = "d2" then ((-1 : ℝ) / 2) else if s = "e1" then ((-1 : ℝ) / 2) else if s = "e2" then ((-1 : ℝ) / 2) else if s = "f" then (4 : ℝ) else if s = "g" then (3 : ℝ) else if s = "h" then (4 : ℝ) else if s = "n" then (2 : ℝ) else 0) "x" (-2 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule23, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule23, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule23, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1, d1 = 2, d2 = -1, e1 = 2, e2 = 1, f = -1, g = 1, m = -1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 2, but the result is not defined at x = 2 (Lean theorem rubi725r10_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule16_counterexample_real : ¬ rule16.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule16.conditions rule16.body rule16.result rule16.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "c" then (1 : ℝ) else if s = "d1" then (2 : ℝ) else if s = "d2" then (-1 : ℝ) else if s = "e1" then (2 : ℝ) else if s = "e2" then (1 : ℝ) else if s = "f" then (-1 : ℝ) else if s = "g" then (1 : ℝ) else if s = "m" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else 0) (2 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule16, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (2 : ℝ) - 1/16 < 2 by norm_num) (show (2 : ℝ) < 2 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule16, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule16.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then (1 : ℝ) else if s = "d1" then (2 : ℝ) else if s = "d2" then (-1 : ℝ) else if s = "e1" then (2 : ℝ) else if s = "e2" then (1 : ℝ) else if s = "f" then (-1 : ℝ) else if s = "g" then (1 : ℝ) else if s = "m" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else 0) "x" (2 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule16, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule16, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule16, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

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
  have hct := S7_2.one_lt_of_eventually_mul (hF.mono fun w hw => (hD w hw).2)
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
    simp [Defined, eval, Interp.real, em1, ep1, S7_2.integrationRec242_ivm1R, S7_2.iv2R, hk1, hS1.le, hS2.le, hS1.ne',
      hS2.ne', hw1.le]
    tauto
  · filter_upwards [hF] with w hw
    have hdw := (hD w hw).1
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.real, em1, hkp, S7_2.integrationRec242_ivm1R, he, hm1, hk0,
      (hD w hw).2]
    tauto
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (-1 + env "c" * t) * Real.sqrt (1 + env "c" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, ep1, S7_2.integrationRec242_ivm1R, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ k * (env "e" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "n" * (env "e" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.real, em1, hkp, S7_2.integrationRec242_ivm1R,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        (env "d" + env "e" * t) ^ j * (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k := by
      simp [rule2_nondegenerate, eval, Interp.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((S7_2.hasDerivAt_arcosh_mul hct).const_mul (env "b")).const_add (env "a")
    have hor : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t (Toolkit.integrationRec242_hasDerivAt_lin (env "d") (env "e") t)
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

/-- 7.2.5 #13 fails over `ℝ` at `b = 0`, `c = 4`, `d1 = 2`, `d2 = -1 / 2`, `e1 = 8`, `e2 = 2`, `f
= 2`, `n = -3`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rule19_fractional_counterexample_real : ¬rule19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule19 h
    (by simp [rule19, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 4 else if s = "d1" ∨ s = "e2" ∨ s = "f" then 2
      else if s = "d2" then -1 / 2 else if s = "e1" then 8 else if s = "n" then -3 else 1)
    (by real_defined [rule19, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats, Toolkit.thirds, Toolkit.defs_more, Toolkit.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule19, h0, h0.ne', pow_pos h0 2, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats, Toolkit.thirds,
        Toolkit.defs_more, Toolkit.more_vals, S7_2.pow_four v]
      have hn := S7_2.near_facts h1 h2
      real_near hn)
  real_defined [rule19, substAtF, List.lookup, Toolkit.root_one, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats,
    Toolkit.thirds, Toolkit.defs_more, Toolkit.more_vals] at hΦ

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
  simp only [Toolkit.section5_7StatedHalf_def_r, Toolkit.section5_7StatedHalf_lt_r, Toolkit.section5_7StatedHalf_root_r, Toolkit.section5_7StatedHalf_rootDef_r] at *
  obtain ⟨⟨⟨h1, h2⟩, h5⟩, h3, h4⟩ := hF
  obtain ⟨-, -, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d1 + e1 * x := h2.mono fun x h => Toolkit.pos_of_half hi h
  have hv : ∀ᶠ x in 𝓝 t, 0 < d2 + e2 * x := h5.mono fun x h => Toolkit.pos_of_half hi h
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

theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl

theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem atd_r (u : ℝ) : Interp.real.fn .arccosh u = Real.arcosh u := rfl

theorem lt_r (u : ℝ) : Interp.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl

theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl

theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

theorem one_lt_of_ev {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, 1 ≤ c * w) : 1 < c * t := by
  by_contra hn
  have hn := not_lt.1 hn
  have hc : c ≠ 0 := by
    intro h0
    have := h.self_of_nhds
    rw [h0, zero_mul] at this
    linarith
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h1 := hb (y := t + ε / 2) (by
      rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    nlinarith
  · have h1 := hb (y := t - ε / 2) (by
      rw [Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    nlinarith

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
  simp only [pow_r, def_r, atd_r, lt_r] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl : m = k := (Interp.real.toInt?_eq _ _).1 hk
  obtain ⟨hD, hC, hA⟩ := hF
  have ht := one_lt_of_ev hC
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
