module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import OSR.Rubi.C7.S7_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_4

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_4_r38 with non-degeneracy conditions (numerically checked) -/
def rule45_nondegenerate : CRule where
  id := "integration.rubi_7_2_4_r38_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)),
    .gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19387
  description := "RUBI 7.2.4 #38"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:38" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#38"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_two_mul_add_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.Next2 OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1400000 in
theorem rule45_nondegenerate_real : rule45_nondegenerate.Holds .real := by
  apply FinalInverse.localScaleSubst rule45_nondegenerate.body (rule45_nondegenerate.integrals[0]!).2 (rule45_nondegenerate.substs[0]!).2 (FinalInverse.scale rule45_nondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rule45_nondegenerate, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rule45_nondegenerate, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rule45_nondegenerate, Defined, eval, Interp.real, hn] at hh
  have en := (intValue?_eq _ _).1 hn
  have g0 := hcs _ (show rule45_nondegenerate.conditions[0]! ∈ _ by simp [rule45_nondegenerate])
  ruleSimp [rule45_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g0
  have g2 := hcs _ (show rule45_nondegenerate.conditions[2]! ∈ _ by simp [rule45_nondegenerate])
  ruleSimp [rule45_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g2
  have g4 := hcs _ (show rule45_nondegenerate.conditions[4]! ∈ _ by simp [rule45_nondegenerate])
  ruleSimp [rule45_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g4
  have g5 := hcs _ (show rule45_nondegenerate.conditions[5]! ∈ _ by simp [rule45_nondegenerate])
  ruleSimp [rule45_nondegenerate,Cond.Holds,Defined,eval,Interp.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rule45_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arcosh (env "c"*t)) ≠0 := by assumption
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
  have phase := FinalInverse.recover (env "a") (env "b") (Real.arcosh (env "c"*t)) hb
  have ct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rule45_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, em, ep, en] at hw
    tauto)
  have openW : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (lt_mem_nhds ct)
  have ps : 0 < 1+env "c"*t := by linarith
  have ns : 0 < -1+env "c"*t := by linarith
  have r0 := mul_ne_zero (Real.sqrt_pos.2 ps).ne' (Real.sqrt_pos.2 ns).ne'
  have r2 : (Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))^2 = ((1+env "c"*t)*(-1+env "c"*t)) := by rw [mul_pow, Real.sq_sqrt ps.le, Real.sq_sqrt ns.le]
  have hbase := Real.cosh_arcosh ct.le
  have hroot := Real.sinh_arcosh ct.le
  rw [show (env "c"*t)^2-1=((1+env "c"*t)*(-1+env "c"*t)) by ring, Real.sqrt_mul ps.le] at hroot
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fac (w:ℝ) : env "d"+env "e"*w^2=(-env "d")*((1+env "c"*w)*(-1+env "c"*w)) := by rw [he]; ring
  refine ⟨(env "b"*(env "c")^(km+1))⁻¹*(-env "d")^kp,(env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    ruleSimp [rule45_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have w1 : 0 < 1+env "c"*w := by linarith only [ow]
    have w2 : 0 < -1+env "c"*w := by linarith only [ow]
    have n1 := w1.ne'
    have n2 := w2.ne'
    have ne1 := zpow_ne_zero kp n1
    have ne2 := zpow_ne_zero kp n2
    simp only [fac,mul_zpow]
    ruleSimp [ne1,ne2,n1,n2]
    refine ⟨⟨⟨fun _ => hc, hb, zpow_ne_zero (km+1) hc⟩, fun hk => False.elim ((not_lt_of_ge pint) hk)⟩, Or.inl ?_, ow.le⟩
    field_simp [ne1, ne2]
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), Defined Interp.real (Function.update env "x" u) (rule45_nondegenerate.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rule45_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arcosh (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹) t
    exact arcosh_affine ct
  · ruleSimp [rule45_nondegenerate, FinalInverse.scale, Defined, eval, Interp.real, em, ep, en,phase,hroot,hbase]
    rw [Toolkit.real_zpow_two_mul_add_one _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [Toolkit.real_zpow_add_one_of (x:=env "c") (m:=km) (fun _ => hc)]
    finishField

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "finishCoefficient" : tactic =>
  `(tactic| simp only [mul_inv_rev] <;> ring_nf <;> simp)

theorem decouple {z u L : ℝ} (hz : 0 < z) (hu : 0 < u) (he : u = L*z) :
    0 < L ∧ Real.sqrt z * (Real.sqrt u)⁻¹ = (Real.sqrt L)⁻¹ := by
  have hl : 0 < L := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hz.le]
  refine ⟨hl, ?_⟩
  rw [he, Real.sqrt_mul hl.le, mul_inv_rev]
  field_simp [(Real.sqrt_pos.mpr hz).ne', (Real.sqrt_pos.mpr hl).ne']

theorem roots {z : ℝ} (hz : 1 < z) :
    Real.sqrt (z^2-1) = Real.sqrt (1+z) * Real.sqrt (-1+z) := by
  rw [← Real.sqrt_mul (by linarith : 0 ≤ 1+z)]
  congr 1
  ring

theorem rule39_source_real : rule39_source.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule39_source.conditions rule39_source.body rule39_source.result rule39_source.integrals rule39_source.substs
  intro env guards t source
  have gn := guards _ (show rule39_source.conditions[1]! ∈ rule39_source.conditions by simp [rule39_source])
  have gp := guards _ (show rule39_source.conditions[2]! ∈ rule39_source.conditions by simp [rule39_source])
  have gm := guards _ (show rule39_source.conditions[3]! ∈ rule39_source.conditions by simp [rule39_source])
  normalise [rule39_source,Cond.Holds,Defined,eval,Interp.real] at gn gp gm
  obtain ⟨k,hk⟩ := gn
  obtain ⟨m,hm⟩ := gm
  have kn : ¬ k < 0 := by
    rw [(intValue?_eq _ _).1 hk] at gp
    have kp : 0 < k := by exact_mod_cast gp
    omega
  have im1 : intValue? (env "m"+1) = some (m+1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm]; push_cast; ring)
  have ge0 := guards _ (show rule39_source.conditions[0]! ∈ rule39_source.conditions by simp [rule39_source])
  normalise [rule39_source,Cond.Holds,Defined,eval,Interp.real] at ge0
  have dom : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [source] with v hv
    normalise [rule39_source,Defined,eval,Interp.real,hk,hm,kn] at hv
    tauto
  have ht := Toolkit.one_lt_mul_of_eventually_one_le dom
  have near : ∀ᶠ v in 𝓝 t, 1 < env "c"*v :=
    (continuous_const.mul continuous_id).continuousAt.eventually (Ioi_mem_nhds ht)
  have hc : env "c" ≠ 0 := by intro hz; norm_num [hz] at ht
  let scale := (Real.sqrt (-(env "d")))⁻¹
  have factors (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule39_source.body)
      (hz : 1 < env "c"*v) :
      Real.sqrt (env "d" + env "e" * v^2) ≠ 0 ∧ Real.sqrt ((env "c"*v)^2-1) * (Real.sqrt (env "d" + env "e" * v^2))⁻¹ = scale := by
    normalise [rule39_source,Defined,eval,Interp.real,hk,hm,kn] at hv
    have h1 : 0 < 1+env "c"*v := by linarith
    have h2 : 0 < -1+env "c"*v := by linarith
    have hp : 0 < env "d"+env "e"*v^2 := by by_contra! hn; have he := Real.sqrt_eq_zero_of_nonpos hn; grind
    have hz2 : 0 < (env "c"*v)^2-1 := by nlinarith [mul_pos h1 h2]
    have eq : env "d" + env "e"*v^2 = (-env "d")*((env "c"*v)^2-1) := by linear_combination (v^2)*ge0
    exact ⟨(Real.sqrt_pos.mpr hp).ne', (decouple hz2 hp eq).2⟩
  have sb := factors t source.self_of_nhds ht
  have sh : Real.sqrt ((env "c"*t)^2-1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (env "c"*t-1)])).ne'
  have hg := (Real.hasDerivAt_arcosh ht).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rule39_source,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    constructor
    · filter_upwards [dom] with v hv
      normalise [rule39_source,Defined,eval,Interp.real,hv]
    · apply Filter.Eventually.of_forall
      intro u
      normalise [rule39_source,Defined,eval,Interp.real,hk,hm,kn,(Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rule39_source.integrals[0]! ∈ rule39_source.integrals by simp [rule39_source])
    normalise [rule39_source,substAt,eval,Interp.real,hk,hm,Real.cosh_arcosh ht.le] at h
    constructor
    · filter_upwards [source,near] with v hv hgt
      have fv := factors v hv hgt
      normalise [rule39_source,Defined,eval,Interp.real,hk,hm,kn] at hv
      normalise [rule39_source,substEnv,substAt,Defined,eval,Interp.real,hk,hm,im1,hc,zpow_ne_zero _ hc]
      grind
    · let K := ((env "c")^(m+1))⁻¹*scale
      have D := ((h.comp t hg).const_mul K)
      apply (D.congr_of_eventuallyEq ?_).congr_deriv
      · normalise [rule39_source,eval,Interp.real,hk,hm,K,Function.comp_apply]
        rw [← sb.2, zpow_add₀ hc, mul_zpow]
        field_simp [hc,sh,zpow_ne_zero m hc]
        ring_nf at sh ⊢
        field_simp [sh]
      · filter_upwards [source,near] with v hv hgt
        have ratio := (factors v hv hgt).2
        rw [roots hgt] at ratio
        normalise [rule39_source,substEnv,substAt,eval,Interp.real,hm,im1,K,Function.comp_apply]
        rw [← ratio]
        finishCoefficient

theorem rule40_source_real : rule40_source.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule40_source.conditions rule40_source.body rule40_source.result rule40_source.integrals rule40_source.substs
  intro env guards t source
  have gn := guards _ (show rule40_source.conditions[2]! ∈ rule40_source.conditions by simp [rule40_source])
  have gp := guards _ (show rule40_source.conditions[3]! ∈ rule40_source.conditions by simp [rule40_source])
  have gm := guards _ (show rule40_source.conditions[4]! ∈ rule40_source.conditions by simp [rule40_source])
  normalise [rule40_source,Cond.Holds,Defined,eval,Interp.real] at gn gp gm
  obtain ⟨k,hk⟩ := gn
  obtain ⟨m,hm⟩ := gm
  have kn : ¬ k < 0 := by
    rw [(intValue?_eq _ _).1 hk] at gp
    have kp : 0 < k := by exact_mod_cast gp
    omega
  have im1 : intValue? (env "m"+1) = some (m+1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm]; push_cast; ring)
  have ge0 := guards _ (show rule40_source.conditions[0]! ∈ rule40_source.conditions by simp [rule40_source])
  normalise [rule40_source,Cond.Holds,Defined,eval,Interp.real] at ge0
  have ge1 := guards _ (show rule40_source.conditions[1]! ∈ rule40_source.conditions by simp [rule40_source])
  normalise [rule40_source,Cond.Holds,Defined,eval,Interp.real] at ge1
  have dom : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [source] with v hv
    normalise [rule40_source,Defined,eval,Interp.real,hk,hm,kn] at hv
    tauto
  have ht := Toolkit.one_lt_mul_of_eventually_one_le dom
  have near : ∀ᶠ v in 𝓝 t, 1 < env "c"*v :=
    (continuous_const.mul continuous_id).continuousAt.eventually (Ioi_mem_nhds ht)
  have hc : env "c" ≠ 0 := by intro hz; norm_num [hz] at ht
  let scale := (Real.sqrt (env "d1"))⁻¹ * (Real.sqrt (-(env "d2")))⁻¹
  have factors (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule40_source.body)
      (hz : 1 < env "c"*v) :
      Real.sqrt (env "d1" + env "e1" * v) * Real.sqrt (env "d2" + env "e2" * v) ≠ 0 ∧ Real.sqrt ((env "c"*v)^2-1) * (Real.sqrt (env "d1" + env "e1" * v) * Real.sqrt (env "d2" + env "e2" * v))⁻¹ = scale := by
    normalise [rule40_source,Defined,eval,Interp.real,hk,hm,kn] at hv
    have h1 : 0 < 1+env "c"*v := by linarith
    have h2 : 0 < -1+env "c"*v := by linarith
    have hp : 0 < env "d1"+env "e1"*v := by by_contra! hn; have he := Real.sqrt_eq_zero_of_nonpos hn; grind
    have hq : 0 < env "d2"+env "e2"*v := by by_contra! hn; have he := Real.sqrt_eq_zero_of_nonpos hn; grind
    have eq1 : env "d1"+env "e1"*v = env "d1"*(1+env "c"*v) := by linear_combination v*ge0
    have eq2 : env "d2"+env "e2"*v = (-env "d2")*(-1+env "c"*v) := by linear_combination v*ge1
    refine ⟨mul_ne_zero (Real.sqrt_pos.mpr hp).ne' (Real.sqrt_pos.mpr hq).ne', ?_⟩
    rw [roots hz, mul_inv_rev]
    dsimp [scale]
    rw [← (decouple h1 hp eq1).2, ← (decouple h2 hq eq2).2]
    ring
  have sb := factors t source.self_of_nhds ht
  have sh : Real.sqrt ((env "c"*t)^2-1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (env "c"*t-1)])).ne'
  have hg := (Real.hasDerivAt_arcosh ht).comp t ((hasDerivAt_id t).const_mul (env "c"))
  constructor
  · intro i hi
    simp only [rule40_source,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    constructor
    · filter_upwards [dom] with v hv
      normalise [rule40_source,Defined,eval,Interp.real,hv]
    · apply Filter.Eventually.of_forall
      intro u
      normalise [rule40_source,Defined,eval,Interp.real,hk,hm,kn,(Real.cosh_pos u).ne']
  · intro Φ hΦ
    have h := hΦ _ (show rule40_source.integrals[0]! ∈ rule40_source.integrals by simp [rule40_source])
    normalise [rule40_source,substAt,eval,Interp.real,hk,hm,Real.cosh_arcosh ht.le] at h
    constructor
    · filter_upwards [source,near] with v hv hgt
      have fv := factors v hv hgt
      normalise [rule40_source,Defined,eval,Interp.real,hk,hm,kn] at hv
      normalise [rule40_source,substEnv,substAt,Defined,eval,Interp.real,hk,hm,im1,hc,zpow_ne_zero _ hc]
      grind
    · let K := ((env "c")^(m+1))⁻¹*scale
      have D := ((h.comp t hg).const_mul K)
      apply (D.congr_of_eventuallyEq ?_).congr_deriv
      · normalise [rule40_source,eval,Interp.real,hk,hm,K,Function.comp_apply]
        rw [← sb.2, zpow_add₀ hc, mul_zpow]
        field_simp [hc,sh,zpow_ne_zero m hc]
        ring_nf at sh ⊢
        field_simp [sh]
      · filter_upwards [source,near] with v hv hgt
        have ratio := (factors v hv hgt).2
        rw [roots hgt] at ratio
        normalise [rule40_source,substEnv,substAt,eval,Interp.real,hm,im1,K,Function.comp_apply]
        rw [← ratio]
        finishCoefficient

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_4_r42 with non-degeneracy conditions (numerically checked) -/
def rule49_nondegenerate : CRule where
  id := "integration.rubi_7_2_4_r42_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 3)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.pow (.var "f") (.int 3)) (.app2 .add (.var "m") (.int 3))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 3))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int (-3)),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 11978
  description := "RUBI 7.2.4 #42"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:42" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#42"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule49_nondegenerate_real : rule49_nondegenerate.Holds .real := by
  apply openDerivative rule49_nondegenerate.body (explicitPart rule49_nondegenerate.result)
    (rule49_nondegenerate.integrals[0]!).2 (coefficient rule49_nondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hk : intValue? (env "m") with _ | k
  · have ht := hF.self_of_nhds
    ruleNorm [rule49_nondegenerate, Defined, eval, Interp.real, hk] at ht
  have ek := (intValue?_eq _ _).mp hk
  have ik1 : intValue? (env "m"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [ek]; push_cast; ring)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have ik3 : intValue? (env "m"+3) = some (k+3) := (intValue?_eq _ _).2 (by rw [ek]; push_cast; ring)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).2 (by norm_num)
  have g2 := hc _ (show rule49_nondegenerate.conditions[2]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  ruleNorm [rule49_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3, Cond.Holds] at g2
  have g3 := hc _ (show rule49_nondegenerate.conditions[3]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  ruleNorm [rule49_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3, Cond.Holds] at g3
  have interior : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [hF] with w hw
    ruleNorm [rule49_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3] at hw
    tauto
  have ht := Toolkit.one_lt_mul_of_eventually_one_le interior
  have gtNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (eventually_gt_nhds ht)
  have hdom := hF.self_of_nhds
  ruleNorm [rule49_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3] at hdom
  have hx : t ≠ 0 := by intro hz; norm_num [hz] at ht
  have hf : env "f" ≠ 0 := g3.1
  have hbase := mul_ne_zero hf hx
  have den3 : env "m"+3 ≠ 0 := by intro h; apply g2; linarith
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rule49_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3]
    grind
  · filter_upwards [hF, gtNear] with w hw hg
    have hplus : 0 < 1+env "c"*w := by linarith
    have hminus : 0 < -1+env "c"*w := by linarith
    have nr1 := (Real.sqrt_pos.2 hplus).ne'
    have nr2 := (Real.sqrt_pos.2 hminus).ne'
    ruleNorm [rule49_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3] at hw ⊢
    grind
  · have hang := Next2.arcosh_affine (a:=env "a") (b:=env "b") ht
    have hlin := (hasDerivAt_id t).const_mul (env "f")
    have hp1 := (hasDerivAt_zpow (k+1) _ (Or.inl hbase)).comp t hlin
    have hp3 := (hasDerivAt_zpow (k+3) _ (Or.inl hbase)).comp t hlin
    ruleNorm [rule49_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, ik3, i3]
    have hd1 := (((hp1.const_mul (env "d")).mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹))
    have hd3 := (((hp3.const_mul (env "e")).mul hang).mul_const ((env "m"+3)⁻¹*(env "f"^3)⁻¹))
    apply (hd1.add hd3).congr_deriv
    simp only [Function.comp_apply, Int.cast_add, Int.cast_one,
      Int.cast_ofNat, mul_one, add_sub_cancel_right, mul_inv_rev] 
    rw [← ek]
    rw [show k+3-1 = k+2 by omega]
    rw [zpow_add₀ hbase k 1, zpow_add₀ hbase k 2, zpow_add₀ hbase k 3]
    simp only [zpow_ofNat]
    field_simp [g3.1, g3.2, den3]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_4_r43 with non-degeneracy conditions (numerically checked) -/
def rule50_nondegenerate : CRule where
  id := "integration.rubi_7_2_4_r43_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 11986
  description := "RUBI 7.2.4 #43"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:43" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#43"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule50_nondegenerate_real : rule50_nondegenerate.Holds .real := by
  apply openDerivative rule50_nondegenerate.body (explicitPart rule50_nondegenerate.result)
    (rule50_nondegenerate.integrals[0]!).2 (coefficient rule50_nondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hk : intValue? (env "p") with _ | k
  · have ht := hF.self_of_nhds
    ruleNorm [rule50_nondegenerate, Defined, eval, Interp.real, hk] at ht
  have ek := (intValue?_eq _ _).mp hk
  have ik1 : intValue? (env "p"+1) = some (k+1) := (intValue?_eq _ _).2 (by rw [ek]; push_cast; ring)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g2 := hc _ (show rule50_nondegenerate.conditions[2]! ∈ rule50_nondegenerate.conditions by simp [rule50_nondegenerate])
  ruleNorm [rule50_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2, Cond.Holds] at g2
  have interior : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [hF] with w hw
    ruleNorm [rule50_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2] at hw
    tauto
  have ht := Toolkit.one_lt_mul_of_eventually_one_le interior
  have gtNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (eventually_gt_nhds ht)
  have hdom := hF.self_of_nhds
  ruleNorm [rule50_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2] at hdom
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rule50_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2]
    grind
  · filter_upwards [hF, gtNear] with w hw hg
    have hplus : 0 < 1+env "c"*w := by linarith
    have hminus : 0 < -1+env "c"*w := by linarith
    have nr1 := (Real.sqrt_pos.2 hplus).ne'
    have nr2 := (Real.sqrt_pos.2 hminus).ne'
    ruleNorm [rule50_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2] at hw ⊢
    grind
  · have hang := Next2.arcosh_affine (a:=env "a") (b:=env "b") ht
    have hlin := (((hasDerivAt_id t).pow 2).const_mul (env "e")).const_add (env "d")
    have hb : env "d"+env "e"*t^2 ≠ 0 ∨ 0 ≤ k+1 := by
      by_cases h : k < 0
      · left; exact hdom.1 h
      · right; omega
    have hpow := (hasDerivAt_zpow (k+1) _ hb).comp t hlin
    ruleNorm [rule50_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hk, ik1, im, i2]
    apply ((hpow.mul hang).mul_const ((env "p"+1)⁻¹*((env "e")⁻¹*(1/2)))).congr_deriv
    simp only [Function.comp_apply, Pi.pow_apply, id_eq, Int.cast_add, Int.cast_one,
      mul_one, add_sub_cancel_right, mul_inv_rev] 
    rw [← ek]
    norm_num
    field_simp [g2.1, g2.2]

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.2.4 #42: raising `m` by 1. -/
theorem rubi724r42Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule49_nondegenerate.conditions
      rule49_nondegenerate.body rule49_nondegenerate.result
      rule49_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule49_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hcs
  have hbbn := chc.mul_near ic hbb
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne hbbr2.self_of_nhds (K.ne_of_closed_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_of_closed_neg_one hbbs2.self_of_nhds
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne hbbr4.self_of_nhds (K.ne_of_closed_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_of_closed_neg_one hbbs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 3) :=
    hba.mono fun x h => K.defined_of_eq (3) h (by push_cast; ring)
  have hg1 : ¬(f) ^ 3 = 0 := by grind
  have hg2 : ¬m + 3 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2, hbbr4, hbbs4] with x hba hbb hbbr2 hbbs2 hbbr4 hbbs4
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_of_closed_neg_one hbbs2
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 3) = P.pow (f * t) m * (f * t) ^ 3 :=
    K.pow_shift hba0 _ _ 3 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbbr2 hbbs2 hbbr4 hbbs4 hd1 hd2 h1 hp1 hp2
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W1 at *
  generalize P.pow (f * t) (m + 3) = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : c ^ 2 * d + e = w1 at *
  generalize hw2 : m + 1 = w2 at *
  generalize hw3 : m + 3 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rule49_nondegenerate_fractional_real : rule49_nondegenerate.HoldsF .real :=
  rubi724r42Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

theorem rule49_nondegenerate_fractional_complex : rule49_nondegenerate.HoldsF .complex :=
  rubi724r42Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex

/-- 7.2.4 #43: raising `p` by 1. -/
theorem rubi724r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule50_nondegenerate.conditions
      rule50_nondegenerate.body rule50_nondegenerate.result
      rule50_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule50_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hbbn := chc.mul_near ic hbb
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne hbbr2.self_of_nhds (K.ne_of_closed_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_of_closed_neg_one hbbs2.self_of_nhds
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne hbbr4.self_of_nhds (K.ne_of_closed_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_of_closed_neg_one hbbs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2, hbbr4, hbbs4] with x hba hbb hbbr2 hbbs2 hbbr4 hbbs4
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_of_closed_neg_one hbbs2
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (p + 1) = P.pow (d + e * t ^ 2) p * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbr2 hbbs2 hbbr4 hbbs4 hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (p + 1) = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule50_nondegenerate_fractional_real : rule50_nondegenerate.HoldsF .real :=
  rubi724r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

theorem rule50_nondegenerate_fractional_complex : rule50_nondegenerate.HoldsF .complex :=
  rubi724r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.4 #44: rewriting as another integral. -/
theorem rubi724r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule53.conditions
      rule53.body rule53.result
      rule53.integrals := by
  intro env hcs t hF
  simp [rule53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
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
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rule53_fractional_real : rule53.HoldsF .real :=
  rubi724r44_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real OrdCalc.real

theorem rule53_fractional_complex : rule53.HoldsF .complex :=
  rubi724r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.4 #45: rewriting as the same integral. -/
theorem rubi724r45_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions
      rule54.body rule54.result
      rule54.integrals := by
  intro env _ t hF
  simp [rule54, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule54_fractional_real : rule54.HoldsF .real :=
  rubi724r45_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule54_fractional_complex : rule54.HoldsF .complex :=
  rubi724r45_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.4 #46: rewriting as the same integral. -/
theorem rubi724r46_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule55.conditions
      rule55.body rule55.result
      rule55.integrals := by
  intro env _ t hF
  simp [rule55, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule55_fractional_real : rule55.HoldsF .real :=
  rubi724r46_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule55_fractional_complex : rule55.HoldsF .complex :=
  rubi724r46_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.2.4 #30, recurrence for `(f x)^m (a + b arcosh(c x))^n / √(d + e x²)` with an integer `m >
  1`. -/
theorem rule37_fractional_real : rule37.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule37.conditions
    rule37.body rule37.result
      rule37.integrals
  intro env hcs t hF
  simp [rule37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨hF0, hC, hA⟩, hR, hS⟩ := hF
  obtain ⟨hce, hn, -, hm⟩ := hcs
  change 0 < n at hn
  change 1 < m at hm
  have ht := Toolkit.one_lt_mul_of_eventually_one_le hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have he : e = -(c ^ 2 * d) := by linarith
  subst he
  have hQp : ∀ᶠ x in 𝓝 t, 0 < d + -(c ^ 2 * d) * x ^ 2 := hS.mono fun x h => by
    refine Real.sqrt_ne_zero'.1 ?_
    rcases h with h | h | h
    · exact h
    · exact h.ne'
    · exact h.1
  have hd : d < 0 := by
    have h0 := hQp.self_of_nhds
    by_contra h
    have h := not_lt.1 h
    nlinarith [mul_nonneg h (show (0 : ℝ) ≤ (c * t) ^ 2 - 1 by nlinarith)]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  have hd0 : d ≠ 0 := hd.ne
  have hm0 : m ≠ 0 := by linarith
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -1 = ↑k := by
    simpa using hFj (-1)
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -2 = ↑k := by
    simpa using hFj (-2)
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have key : ∀ x, 1 < c * x →
      √(d + -(c ^ 2 * d) * x ^ 2) = √(-d) * (√(1 + c * x) * √(-1 + c * x)) := by
    intro x hx
    rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring,
      Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals first | assumption | (left; simp [hc0, hd0, hm0])
  have hQt := hQp.self_of_nhds
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + -(c ^ 2 * d) * x ^ 2) (-(c ^ 2 * d) * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-(c ^ 2 * d))).const_add d).congr_deriv ?_
    push_cast
    ring
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + -1) (Or.inl hfx0)
  have dSq := dQ.sqrt hQt.ne'
  have dP := (((Toolkit.hasDerivAt_arcosh_const_mul ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dFm dP
  have main := (((((dFm.const_mul f).mul dSq).mul dP).const_mul (-(c ^ 2 * d) * m)⁻¹).sub
    (i1.const_mul (b * f * n * (c * m)⁻¹ * (√(-d))⁻¹))).add
      (i2.const_mul (f ^ 2 * (m + -1) * (c ^ 2 * m)⁻¹))
  have hk : √(-d) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    rw [key x hx]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
    ring
  · have hU0 : 0 < 1 + c * t := by linarith
    have hW0 : 0 < -1 + c * t := by linarith
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hk2 := Real.sq_sqrt (show (0 : ℝ) ≤ -d by linarith)
    have e1 : (f * t) ^ (m + -1) = (f * t) ^ (m + -2) * (f * t) := by
      rw [show m + -1 = m + -2 + 1 by ring, Real.rpow_add_one hfx0]
    have e0 : (f * t) ^ m = (f * t) ^ (m + -2) * (f * t) * (f * t) := by
      have h : m + -2 + 1 + 1 = m := by ring
      conv_lhs => rw [← h]
      rw [Real.rpow_add_one hfx0, Real.rpow_add_one hfx0]
    simp only [Pi.mul_apply]
    rw [show m + -1 + -1 = m + -2 by ring, e1, e0, key t ht]
    have hs : √(1 + c * t) ^ 2 * √(-1 + c * t) ^ 2 = c ^ 2 * t ^ 2 - 1 := by
      rw [hu, hw]
      ring
    field_simp
    linear_combination (-(f ^ 2 * (f * t) ^ (m + -2) * (t * c * b * n *
      (a + b * Real.arcosh (c * t)) ^ (n + -1) * √(1 + c * t) * √(-1 + c * t))) +
      f ^ 2 * (f * t) ^ (m + -2) * (a + b * Real.arcosh (c * t)) ^ n * (1 - m) *
        (√(1 + c * t) ^ 2 * √(-1 + c * t) ^ 2)) * hk2 -
      f ^ 2 * (f * t) ^ (m + -2) * (a + b * Real.arcosh (c * t)) ^ n * (1 - m) * d * hs

/-- 7.2.4 #31, recurrence for `(f x)^m (a + b arcosh(c x))^n / (√(d1 + e1 x) √(d2 + e2 x))` with an
  integer `m > 1`. -/
theorem rule38_fractional_real : rule38.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule38.conditions
    rule38.body rule38.result
      rule38.integrals
  intro env hcs t hF
  simp [rule38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨hF0, hC, hA⟩, ⟨hR1, hR2⟩, hS⟩ := hF
  obtain ⟨he1, he2, hn, -, hm⟩ := hcs
  change 0 < n at hn
  change 1 < m at hm
  subst he1 he2
  have ht := Toolkit.one_lt_mul_of_eventually_one_le hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have hQp : ∀ᶠ x in 𝓝 t, 0 < d1 + c * d1 * x ∧ 0 < d2 + -(c * d2) * x := hS.mono fun x h => by
    have h' : √(d1 + c * d1 * x) * √(d2 + -(c * d2) * x) ≠ 0 := by
      rcases h with h | h | h
      · exact mul_ne_zero h.1 h.2
      · exact h.ne'
      · exact h.1
    exact ⟨Real.sqrt_ne_zero'.1 (left_ne_zero_of_mul h'),
      Real.sqrt_ne_zero'.1 (right_ne_zero_of_mul h')⟩
  have hd1 : 0 < d1 := by
    have h0 := hQp.self_of_nhds.1
    rw [show d1 + c * d1 * t = d1 * (1 + c * t) by ring] at h0
    exact pos_of_mul_pos_left h0 (by linarith)
  have hd2 : 0 < -d2 := by
    have h0 := hQp.self_of_nhds.2
    rw [show d2 + -(c * d2) * t = -d2 * (-1 + c * t) by ring] at h0
    exact pos_of_mul_pos_left h0 (by linarith)
  have hd2' : d2 ≠ 0 := by linarith
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  have hm0 : m ≠ 0 := by linarith
  have key1 : ∀ x, 1 < c * x → √(d1 + c * d1 * x) = √d1 * √(1 + c * x) := by
    intro x hx
    rw [show d1 + c * d1 * x = d1 * (1 + c * x) by ring, Real.sqrt_mul hd1.le]
  have key2 : ∀ x, 1 < c * x → √(d2 + -(c * d2) * x) = √(-d2) * √(-1 + c * x) := by
    intro x hx
    rw [show d2 + -(c * d2) * x = -d2 * (-1 + c * x) by ring, Real.sqrt_mul hd2.le]
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -1 = ↑k := by
    simpa using hFj (-1)
  have hF2 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + -2 = ↑k := by
    simpa using hFj (-2)
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have r1 : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c * x := hC'.mono fun x hx => by linarith
  have r2 : ∀ᶠ x in 𝓝 t, 0 ≤ -1 + c * x := hC'.mono fun x hx => by linarith
  have hs1 : ∀ᶠ x in 𝓝 t, ¬√(d1 + c * d1 * x) = 0 ∨ 0 < √(d1 + c * d1 * x) ∨
      √(d1 + c * d1 * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl (Real.sqrt_pos.2 h.1).ne'
  have hs2 : ∀ᶠ x in 𝓝 t, ¬√(d2 + -(c * d2) * x) = 0 ∨ 0 < √(d2 + -(c * d2) * x) ∨
      √(d2 + -(c * d2) * x) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl (Real.sqrt_pos.2 h.2).ne'
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals first | assumption | (left; simp [hc0, hd1.ne', hd2', hm0])
  have q1 := hQp.self_of_nhds.1
  have q2 := hQp.self_of_nhds.2
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ1 : HasDerivAt (fun x => d1 + c * d1 * x) (c * d1) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * d1)).const_add d1
  have dQ2 : HasDerivAt (fun x => d2 + -(c * d2) * x) (-(c * d2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(c * d2))).const_add d2
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + -1) (Or.inl hfx0)
  have dP := (((Toolkit.hasDerivAt_arcosh_const_mul ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dFm dP
  have main := ((((((dFm.const_mul f).mul (dQ1.sqrt q1.ne')).mul (dQ2.sqrt q2.ne')).mul
    dP).const_mul
    (c * d1 * -(c * d2) * m)⁻¹).sub
    (i1.const_mul (b * f * n * (c * m)⁻¹ * ((√d1)⁻¹ * (√(-d2))⁻¹)))).add
      (i2.const_mul (f ^ 2 * (m + -1) * (c ^ 2 * m)⁻¹))
  have k1 : √d1 ≠ 0 := Real.sqrt_ne_zero'.2 hd1
  have k2 : √(-d2) ≠ 0 := Real.sqrt_ne_zero'.2 hd2
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : √(1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have w0 : √(-1 + c * x) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    rw [key1 x hx, key2 x hx]
    generalize √(1 + c * x) = u at u0 ⊢
    generalize √(-1 + c * x) = w at w0 ⊢
    field_simp
    ring
  · have hU0 : 0 < 1 + c * t := by linarith
    have hW0 : 0 < -1 + c * t := by linarith
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hk1 := Real.sq_sqrt hd1.le
    have hk2 := Real.sq_sqrt hd2.le
    have e1 : (f * t) ^ (m + -1) = (f * t) ^ (m + -2) * (f * t) := by
      rw [show m + -1 = m + -2 + 1 by ring, Real.rpow_add_one hfx0]
    have e0 : (f * t) ^ m = (f * t) ^ (m + -2) * (f * t) * (f * t) := by
      have h : m + -2 + 1 + 1 = m := by ring
      conv_lhs => rw [← h]
      rw [Real.rpow_add_one hfx0, Real.rpow_add_one hfx0]
    simp only [Pi.mul_apply]
    rw [show m + -1 + -1 = m + -2 by ring, e1, e0, key1 t ht, key2 t ht]
    field_simp
    have hu' : √(1 + t * c) ^ 2 = 1 + t * c := by rw [mul_comm t c]; exact hu
    have hw' : √(-1 + t * c) ^ 2 = -1 + t * c := by rw [mul_comm t c]; exact hw
    ring_nf
    simp only [hu', hw', hk1, hk2]
    ring_nf

/-- 7.2.4 #23, recurrence for `(f x)^m (d1 + e1 x)^p (d2 + e2 x)^p (a + b arcosh(c x))^n` with `p <
  -1`, `m ≤ 1`. -/
theorem rule28_fractional_real : rule28.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule28.conditions
    rule28.body rule28.result
      rule28.integrals
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arccosh_eq, Toolkit.real_arccosh_defined_iff] at *
  obtain ⟨⟨⟨hF0, hQ1⟩, hQ2⟩, hC, hA⟩ := hF
  obtain ⟨hp1, he1, he2⟩ := hcs
  have hfx0 : f * t ≠ 0 := by
    rcases hF0.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have hFj : ∀ j : ℤ, ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + j = ↑k := fun j =>
    hF0.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + j, by push_cast; linarith⟩⟩
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfx0
  have hF1 : ∀ᶠ x in 𝓝 t, 0 < f * x ∨ f * x ≠ 0 ∧ ∃ k : ℤ, m + 1 = ↑k := by
    simpa using hFj 1
  subst he1 he2
  have ht := Toolkit.one_lt_mul_of_eventually_one_le hC
  have hC' : ∀ᶠ x in 𝓝 t, 1 < c * x :=
    ((by fun_prop : Continuous fun x : ℝ => c * x).tendsto t).eventually (lt_mem_nhds ht)
  have f1 : ∀ x, d1 + c * d1 * x = d1 * (1 + c * x) := fun x => by ring
  have f2 : ∀ x, d2 + -(c * d2) * x = -d2 * (-1 + c * x) := fun x => by ring
  have k1 : 0 < d1 ∨ ∃ k : ℤ, p = k := by
    rcases hQ1.self_of_nhds with h | h
    · left
      rw [f1] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have k2 : 0 < -d2 ∨ ∃ k : ℤ, p = k := by
    rcases hQ2.self_of_nhds with h | h
    · left
      rw [f2] at h
      exact pos_of_mul_pos_left h (by linarith)
    · exact Or.inr h.2
  have q1 : d1 + c * d1 * t ≠ 0 := by
    rcases hQ1.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have q2 : d2 + -(c * d2) * t ≠ 0 := by
    rcases hQ2.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have l1 : ∀ x, 1 < c * x → (d1 + c * d1 * x) ^ p = d1 ^ p * (1 + c * x) ^ p := fun x hx => by
    rw [f1, Toolkit.real_mul_rpow_of (by linarith) k1]
  have l2 : ∀ x, 1 < c * x → (d2 + -(c * d2) * x) ^ p = (-d2) ^ p * (-1 + c * x) ^ p :=
    fun x hx => by rw [f2, Toolkit.real_mul_rpow_of (by linarith) k2]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arcosh (c * x) ∨
      a + b * Real.arcosh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hQ1' : ∀ᶠ x in 𝓝 t, 0 < d1 + c * d1 * x ∨ d1 + c * d1 * x ≠ 0 ∧ ∃ k : ℤ, p + 1 = ↑k :=
    hQ1.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + 1, by push_cast; linarith⟩⟩
  have hQ2' : ∀ᶠ x in 𝓝 t, 0 < d2 + -(c * d2) * x ∨
      d2 + -(c * d2) * x ≠ 0 ∧ ∃ k : ℤ, p + 1 = ↑k :=
    hQ2.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k + 1, by push_cast; linarith⟩⟩
  have hUq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < 1 + c * x ∨ 1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hWq : ∀ q : ℝ, ∀ᶠ x in 𝓝 t, 0 < -1 + c * x ∨ -1 + c * x ≠ 0 ∧ ∃ k : ℤ, q = ↑k :=
    fun q => hC'.mono fun x hx => Or.inl (by linarith)
  have hU1 : ∀ᶠ x in 𝓝 t, ¬(1 + c * x) ^ p = 0 ∨ 0 < (1 + c * x) ^ p ∨
      (1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have hW1 : ∀ᶠ x in 𝓝 t, ¬(-1 + c * x) ^ p = 0 ∨ 0 < (-1 + c * x) ^ p ∨
      (-1 + c * x) ^ p ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hC'.mono fun x hx => Or.inl (Real.rpow_pos_of_pos (by linarith) p).ne'
  have hd1 : d1 ≠ 0 := by
    rintro rfl
    simp at q1
  have hd2' : d2 ≠ 0 := by
    rintro rfl
    simp at q2
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht
    linarith
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _
  · repeat' apply And.intro
    all_goals first | assumption | exact hUq _ | exact hWq _ | (left; simp [hd1, hd2', hp1, hf0])
  have hU0 : 0 < 1 + c * t := by linarith
  have hW0 : 0 < -1 + c * t := by linarith
  have hA0 : a + b * Real.arcosh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ1 : HasDerivAt (fun x => d1 + c * d1 * x) (c * d1) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * d1)).const_add d1
  have dQ2 : HasDerivAt (fun x => d2 + -(c * d2) * x) (-(c * d2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(c * d2))).const_add d2
  have dF : HasDerivAt (fun x => f * x) f t := by simpa using (hasDerivAt_id t).const_mul f
  have dFm := dF.rpow_const (p := m + 1) (Or.inl hfx0)
  have dP1 := dQ1.rpow_const (p := p + 1) (Or.inl q1)
  have dP2 := dQ2.rpow_const (p := p + 1) (Or.inl q2)
  have dP := (((Toolkit.hasDerivAt_arcosh_const_mul ht).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg, add_neg_cancel_right] at dFm dP1 dP2 dP
  have main := (((((dFm.mul dP1).mul dP2).mul dP).const_mul
    (-(2 * d1 * d2 * f * (p + 1))⁻¹)).add
    (i1.const_mul ((m + 2 * p + 3) * (2 * d1 * d2 * (p + 1))⁻¹))).sub
      (i2.const_mul (b * c * n * (2 * f * (p + 1))⁻¹ * (d1 ^ p * (-d2) ^ p)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hC'] with x hx
    have u0 : (1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    have w0 : (-1 + c * x) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    rw [l1 x hx, l2 x hx]
    generalize (1 + c * x) ^ p = u at u0 ⊢
    generalize (-1 + c * x) ^ p = w at w0 ⊢
    field_simp
    ring
  · have hd2 : -d2 ≠ 0 := neg_ne_zero.2 hd2'
    have u0 : √(1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hU0
    have w0 : √(-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 hW0
    have U0 : (1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hU0 p).ne'
    have W0 : (-1 + c * t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hW0 p).ne'
    have U1 : 1 + c * t ≠ 0 := hU0.ne'
    have W1 : -1 + c * t ≠ 0 := hW0.ne'
    have hu := Real.sq_sqrt hU0.le
    have hw := Real.sq_sqrt hW0.le
    have hu' : √(1 + t * c) ^ 2 = 1 + t * c := by rw [mul_comm t c]; exact hu
    have hw' : √(-1 + t * c) ^ 2 = -1 + t * c := by rw [mul_comm t c]; exact hw
    have eF1 : (f * t) ^ (m + 1) = (f * t) ^ m * (f * t) := Real.rpow_add_one hfx0 m
    simp only [Pi.mul_apply]
    rw [eF1, Real.rpow_add_one q1, Real.rpow_add_one q2,
      Toolkit.real_rpow_add_half hU0, Toolkit.real_rpow_add_half hW0, l1 t ht, l2 t ht, f1, f2]
    have inv : (√(1 + c * t) * √(-1 + c * t))⁻¹ =
        √(1 + c * t) * √(-1 + c * t) * ((1 + c * t) * (-1 + c * t))⁻¹ := by
      field_simp
      rw [hu, hw]
    rw [inv]
    field_simp
    ring_nf
    have hq : -1 + t ^ 2 * c ^ 2 ≠ 0 := by nlinarith
    linear_combination t * (f * t) ^ m * d1 ^ p * c * (1 + t * c) ^ p * (-d2) ^ p *
      (-1 + t * c) ^ p * b * √(1 + t * c) * √(-1 + t * c) * n *
        (a + b * Real.arcosh (t * c)) ^ (-1 + n) * mul_inv_cancel₀ hq

end

end OSR.Rubi.S7_2_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_2_4.rule45_real : OSR.Rubi.S7_2_4.rule45.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_4.rule45_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_4.rule45, OSR.Rubi.S7_2_4.rule45_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule45])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S7_2_4.rule45])
      have h2 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule45])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule45])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule45])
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
    OSR.Rubi.S7_2_4.rule45_nondegenerate_real

theorem OSR.Rubi.S7_2_4.rule49_fractional_real : OSR.Rubi.S7_2_4.rule49.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_2_4.rule49_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_4.rule49, OSR.Rubi.S7_2_4.rule49_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_2_4.rule49])
      have h1 := h (.ne (.var "m") (.int (-3))) (by simp [OSR.Rubi.S7_2_4.rule49])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule49])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule49])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_4.rule49_nondegenerate_fractional_real

theorem OSR.Rubi.S7_2_4.rule49_real : OSR.Rubi.S7_2_4.rule49.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_4.rule49_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_4.rule49, OSR.Rubi.S7_2_4.rule49_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_2_4.rule49])
      have h1 := h (.ne (.var "m") (.int (-3))) (by simp [OSR.Rubi.S7_2_4.rule49])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule49])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule49])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_4.rule49_nondegenerate_real

theorem OSR.Rubi.S7_2_4.rule50_fractional_real : OSR.Rubi.S7_2_4.rule50.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_2_4.rule50_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_4.rule50, OSR.Rubi.S7_2_4.rule50_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule50])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_2_4.rule50])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule50])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule50])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_4.rule50_nondegenerate_fractional_real

theorem OSR.Rubi.S7_2_4.rule50_real : OSR.Rubi.S7_2_4.rule50.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_2_4.rule50_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_2_4.rule50, OSR.Rubi.S7_2_4.rule50_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule50])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_2_4.rule50])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule50])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_2_4.rule50])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_2_4.rule50_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule47_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule47, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz1 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c * x + 1)) * h)
  have hz3 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c
      * x - 1)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c * x - 1)) * h)
  have hz4 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c
      * x + 1)⁻¹ := zpow_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1
      * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹) := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4]
  have hp1 := L.half_pow (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c
      * x + 1) ^ k1 * (c * x + 1)⁻¹))) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.int_pow (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (c * x - 1) ^ k1 * (c
      * x + 1) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H11, H12⟩, hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H10))⟩, H9, hp2.1⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx1 : P.pow (f * x) m ≠ 0 := (L.pow_ne H9)
    have hx2 : P.pow (a + b * I.fn .arccosh (c * x)) n ≠ 0 := (L.pow_ne H12)
    have hx3 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    have hx5 : (c * x - 1) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
    have hx6 : (c * x + 1) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx7 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
    have hn4 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn5 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
    have hs1 := L.root_sq _ hr1
    have hn6 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
      rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
    have hd1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn6
    generalize I.fn .arccosh (c * x) = X1 at *
    generalize P.pow (f * x) m = X2 at *
    generalize P.pow (a + b * X1) n = X3 at *
    generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
    generalize d ^ k1 = X6 at *
    generalize (c * x - 1) ^ k1 = X7 at *
    generalize (c * x + 1) ^ k1 = X8 at *
    obtain rfl : d = X4 ^ 2 / (-(c ^ 2
        * x ^ 2) + 1) := (eq_div_iff hd1).2 (by linear_combination -hs1)
    have hv_hs1 := (div_ne_zero_iff.1 H3).1
    generalize eD1 : c * x - 1 = D1 at *
    generalize eD2 : c * x + 1 = D2 at *
    field_simp
    subst eD1 eD2
    field_simp
    ring
  · rw [hsg]
    have hx1 : P.pow (f * x) m ≠ 0 := (L.pow_ne H9)
    have hx2 : P.pow (a + b * I.fn .arccosh (c * x)) n ≠ 0 := (L.pow_ne H12)
    have hx3 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    have hx5 : (c * x - 1) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
    have hx6 : (c * x + 1) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx7 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
    have hn4 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn5 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
    have hs1 := L.root_sq _ hr1
    have hn6 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
      rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
    have hd1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn6
    generalize I.fn .arccosh (c * x) = X1 at *
    generalize P.pow (f * x) m = X2 at *
    generalize P.pow (a + b * X1) n = X3 at *
    generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
    generalize d ^ k1 = X6 at *
    generalize (c * x - 1) ^ k1 = X7 at *
    generalize (c * x + 1) ^ k1 = X8 at *
    obtain rfl : d = X4 ^ 2 / (-(c ^ 2
        * x ^ 2) + 1) := (eq_div_iff hd1).2 (by linear_combination -hs1)
    have hv_hs1 := (div_ne_zero_iff.1 H3).1
    generalize eD1 : c * x - 1 = D1 at *
    generalize eD2 : c * x + 1 = D2 at *
    field_simp
    subst eD1 eD2
    field_simp
    ring

theorem rule47_fractional_real : rule47.HoldsF .real := rule47_linear Laws.real

theorem rule47_fractional_complex : rule47.HoldsF .complex := rule47_linear Laws.complex

theorem rule48_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p, env "d2" = d2,
      env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨rfl, rfl, Hg1, -, ⟨k1, hi1⟩, Hg2, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12, H13⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz1 : d1 ^ (k1 - 1) = d1 ^ k1
      * d1⁻¹ := zpow_shift (n := k1) (L.root_of_pos _ Hg1).2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d1 * h)
  have hz2 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c
      * x + 1)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (d1 + c * d1 * x) ^ (k1 - 1) = d1 ^ k1 * d1⁻¹ * ((c * x + 1) ^ k1 * (c
      * x + 1)⁻¹) := by
    rw [show d1 + c * d1 * x = d1 * (c * x + 1) by ring, mul_zpow, hz1, hz2]
  have hp1 := L.half_pow (v := d1 + c * d1 * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (d1 + c * d1
      * x) 2 * (d1 ^ k1 * d1⁻¹ * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹))) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H11 (by ring)
  have hz3 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : d2 ≠ 0 := fun h => H5 (by linear_combination -c * h)
  have hz4 : d2 ^ (k1 - 1) = d2 ^ k1
      * d2⁻¹ := zpow_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn3 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination -d2 * h)
  have hz5 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c
      * x - 1)⁻¹ := zpow_shift (n := k1) hn3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (d2 + -1 * c * d2 * x) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d2 ^ k1 * d2⁻¹)
      * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) := by
    rw [show d2 + -1 * c * d2 * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow, hz3,
        hz4, hz5]
  have hp2 := L.half_pow (v := d2 + -1 * c * d2
      * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (d2 + -1 * c * d2 * x) 2 * ((-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ * (d2 ^ k1 * d2⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹))) (k1 - 1) H11
      (by push_cast; ring) (by rw [hb2])
  have hp3 := L.int_pow (v := d1 + c * d1 * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := d1 ^ k1
      * (c * x + 1) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d1 + c * d1 * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp4 := L.int_pow (v := d2 + -1 * c * d2 * x) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k1 * d2 ^ k1 * (c * x - 1) ^ k1) k1 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show d2 + -1 * c * d2 * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn4 : I.root (d1 + c * d1 * x) 2 * I.root (d2 + -1 * c * d2 * x) 2 ≠ 0 := by
    rw [show I.root (d1 + c * d1 * x) 2 * I.root (d2 + -1 * c * d2 * x) 2 = I.root (d2 + -1 * c
        * d2 * x) 2 * I.root (d1 + c * d1 * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne hr2 (L.pow.ne_zero _ _ H11))) ((L.root_ne hr1 (L.pow.ne_zero _ _ H10)))
  refine ⟨⟨⟨⟨H12, H13⟩, ⟨hr1, hr2⟩, hn4⟩, ⟨H9, hp3.1⟩, hp4.1⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hq_1 : I.root (d2 + -1 * c * d2 * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + c * d1 * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hn5 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn6 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn8 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hx3 : I.root (d2 + -1 * c * d2 * x) 2 ≠ 0 := (L.root_ne hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + c * d1 * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        (P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f * x) m * (c * x + 1) ^ k1 * (c
            * x - 1) ^ k1 * d1 ^ k1 * d2 ^ k1 * I.root (d1 + c * d1 * x) 2 / (d1 * d2
            * I.root (d2 + -1 * c * d2 * x) 2 * (c * x - 1) * (c * x + 1)))
            * hq_1 + (-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f * x) m * (c
            * x + 1) ^ k1 * (c * x - 1) ^ k1 * d1 ^ k1 * d2 ^ k1) / (d1 * I.root (d2 + -1 * c
            * d2 * x) 2 * I.root (d1 + c * d1 * x) 2 * (c * x + 1))) * hq_2
  · rw [hsg]
    have hq_1 : I.root (d2 + -1 * c * d2 * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + c * d1 * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hn5 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn6 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn8 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hx3 : I.root (d2 + -1 * c * d2 * x) 2 ≠ 0 := (L.root_ne hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + c * d1 * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        (-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f * x) m * (c * x + 1) ^ k1 * (c
            * x - 1) ^ k1 * d1 ^ k1 * d2 ^ k1 * I.root (d1 + c * d1 * x) 2 / (d1 * d2
            * I.root (d2 + -1 * c * d2 * x) 2 * (c * x - 1) * (c * x + 1))))
            * hq_1 + (-(-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f * x) m * (c
            * x + 1) ^ k1 * (c * x - 1) ^ k1 * d1 ^ k1 * d2 ^ k1) / (d1 * I.root (d2 + -1 * c
            * d2 * x) 2 * I.root (d1 + c * d1 * x) 2 * (c * x + 1)))) * hq_2

theorem rule48_fractional_real : rule48.HoldsF .real := rule48_linear Laws.real

theorem rule48_fractional_complex : rule48.HoldsF .complex := rule48_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule45_fractional_real : CRule.HoldsF rule45 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq : (env "c") ^ 2 * (env "d") + (env "e") = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq, Interp.real] using (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
    have hm : ∃ k : ℤ, (env "m") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    have hb : (env "b") ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i :=
        8) rfl))
    have hc : (env "c") ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i :=
        9) rfl))
    have hd : (env "d") ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i :=
        5) rfl))
    refine ⟨((env "b") * (env "c") ^ ((env "m") + 1))⁻¹ * (-(env "d")) ^ (env "p"), fun v =>
        (env "a") + (env "b") * Real.arcosh ((env "c") * v), fun v hF => ?_⟩
    dsimp only [rule45] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_nat,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨k₁, k₃⟩, k₂, k₄⟩ := hF₀
    have hv : v ≠ 0 := k₁.elim (fun h => h.ne') fun h => h.1
    have w₁ := RealRule.above hc (hF.mono fun w h => h.2.1)
    have hu : 0 < ((env "c") * v) ^ 2 - 1 := by nlinarith
    have u₁ : 0 < 1 + (env "c") * v := by linarith
    have u₂ : 0 < -1 + (env "c") * v := by linarith
    have e : (1 + (env "c") * v) ^ (env "p") * (-1 + (env "c") * v) ^ (env "p") =
        (((env "c") * v) ^ 2 - 1) ^ (env "p") := by
      rw [← Real.mul_rpow u₁.le u₂.le]
      ring_nf
    have e₁ : (env "d") + (env "e") * v ^ 2 = -(env "d") * (((env "c") * v) ^ 2 - 1) := by
      rw [show (env "e") = -((env "c") ^ 2 * (env "d")) by linarith]
      ring
    have e₂ : -1 * (env "a") * ((env "b"))⁻¹ + ((env "a") + (env "b") * Real.arcosh
        ((env "c") * v)) * ((env "b"))⁻¹ = Real.arcosh ((env "c") * v) := by
      field_simp
      ring
    rw [e₁] at k₃
    have hp : (∃ k : ℤ, (env "p") = k) ∨ 0 < -(env "d") :=
      k₃.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right hu).1 h
    rw [e₁, e₂, RealRule.mul_base hp hu, Real.cosh_arcosh w₁.le, Real.sinh_arcosh w₁.le,
        RealRule.sqrt_rpow hu, RealRule.mul_int hm,
      Real.rpow_add_one hc]
    have s := Real.sqrt_pos.2 hu
    have q := Real.rpow_pos_of_pos hu (env "p")
    have r := RealRule.rpow_ne (.inl hm) hc
    refine ⟨w₁.le, fun E hE hx => ?_, ⟨⟨k₄, ⟨hb, hb⟩, .inr ⟨mul_ne_zero hc hv, hm⟩⟩, ⟨hb, hb⟩,
        .inl s⟩, _,
      (((Real.hasStrictDerivAt_arcosh w₁).comp v ((hasStrictDerivAt_id v).const_mul
        (env "c"))).const_mul (env "b")).const_add (env "a"), ?_, ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d" (by decide)
        (by decide), hE "e" (by decide) (by decide), hE "m" (by decide) (by decide), hE "p"
        (by decide) (by decide), e, e₁,
        RealRule.mul_base hp hu, Real.rpow_add_one hc]
      exact ⟨⟨⟨.inr ⟨hc, hm.imp' (· + 1) fun k h => by push_cast; rw [h]⟩, mul_ne_zero hb
          (mul_ne_zero r hc)⟩, k₃, ⟨.inl u₁, .inl u₂⟩, q.ne'⟩, by
        generalize (((env "c") * v) ^ 2 - 1) ^ (env "p") = Q at q ⊢
        field_simp⟩
    · simp [hb, hc, s.ne']
    · generalize (((env "c") * v) ^ 2 - 1) ^ (env "p") = Q at q ⊢
      generalize √(((env "c") * v) ^ 2 - 1) = S at s ⊢
      generalize ((env "a") + (env "b") * Real.arcosh ((env "c") * v)) ^ (env "n") = T
      generalize (-(env "d")) ^ (env "p") = D
      field_simp

end

end OSR.Rubi.S7_2_4
