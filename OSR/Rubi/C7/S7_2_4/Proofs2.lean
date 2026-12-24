module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.Statements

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

end

end OSR.Rubi.S7_2_4

/-! ## Rules proved by a record with the same or weaker conditions -/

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
  obtain ⟨rfl, rfl, ⟨k1, hi1⟩, Hg2, -, -, H1, H2, hn0, H3, H4, -, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12, H13⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz1 : d1 ^ (k1 - 1) = d1 ^ k1
      * d1⁻¹ := zpow_shift (n := k1) hn0 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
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
    have hx1 : d1 ≠ 0 := hn0
    have hn5 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn6 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn8 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := hn0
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
    have hx1 : d1 ≠ 0 := hn0
    have hn5 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn6 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn8 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := hn0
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

end OSR.Rubi.S7_2_4
