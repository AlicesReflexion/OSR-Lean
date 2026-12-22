module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.RealDerivatives
public import OSR.Toolkit.Statements
public import OSRTest.Calculus
public import OSR.Toolkit.CarriedIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_2

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:Interp K) (E:String → K)

theorem rule16_real : rule16.Holds .real := by
  apply Toolkit.recursive
  intro env _ w
  exact Toolkit.mulRel _ _ _ (Toolkit.powRel _ _ _ (Toolkit.addRel _ _ _ (Toolkit.mulRel _ _ _ (S7_3.atanhRel _ _))))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem atanhWeightedParts_p_binder (env : String → ℝ) (g : ∀ c ∈ rule7.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show rule7.conditions[0]! ∈ rule7.conditions by simp [rule7])
  have gp := g _ (show rule7.conditions[1]! ∈ rule7.conditions by simp [rule7])
  norm_num [rule7, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩

theorem rule7_real : rule7.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule7.conditions rule7.body rule7.result rule7.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := atanhWeightedParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule7,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  rcases hm0 : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule7,Defined,eval,Interp.real,hm0] at hs
  have em := (intValue?_eq _ _).1 hm0
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have hS : intValue? (env "m" + env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en];push_cast;rfl)
  have mne := guards _ (show rule7.conditions[4]! ∈ rule7.conditions by simp [rule7])
  simp [rule7,Cond.Holds,Defined,eval,Interp.real] at mne
  have nonzero : env "m" + 1 ≠ 0 := by intro h; apply mne;linarith
  have nonzero' : (m:ℝ) + 1 ≠ 0 := by rwa [← em]
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) rule7.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n))
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [rule7,Defined,eval,Interp.real,hn,hP,hm0] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      have lo : -1 < env "c"*t^n := by tauto
      have hi : env "c"*t^n < 1 := by tauto
      intro eq
      nlinarith [mul_pos (by linarith : 0<1+env "c"*t^n) (by linarith : 0<1-env "c"*t^n)]
    ·
      have dd := (Toolkit.hasDerivAt_artanh_of_mem (x := env "c"*t^n) (by tauto) (by tauto)).comp t (Toolkit.hasDerivAt_const_mul_zpow n dn)
      apply dd.congr_deriv
      ring
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule7,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [rule7,Defined,eval,Interp.real,hn,hP,hm,h2,hm0,hM,hS,Toolkit.real_zpow_two_mul] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rule7,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS] at h ⊢
    grind
  · have sr := slopes (rule7.integrals[0]!) (by simp [rule7])
    norm_num [rule7,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS,Toolkit.real_zpow_two_mul] at sr ⊢
    have angle := Toolkit.hasDerivAt_affine_comp_zpow (env "a") (env "b") p hp ang

    have dmt : m<0 → t≠0 := by
      have h := source.self_of_nhds
      norm_num [rule7,Defined,eval,Interp.real,hm0,hn,hP] at h
      tauto
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) (((m:ℝ)+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (by by_cases z:t=0;exact Or.inr (by by_contra! h; exact dmt (by omega) z);exact Or.inl z) using 1
      push_cast
      simp
    apply (((dw.mul angle).mul_const (env "m"+1)⁻¹).add (sr.const_mul (env "b"*env "c"*env "n"*env "p"*(env "m"+1)⁻¹)).neg).congr_deriv
    rw [en,ep,em]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul] at *
    have h := Toolkit.weighted_slope t m n dmt dn
    field_simp [nonzero']
    linear_combination (norm := ring_nf) (env "b")*(env "c")*(p:ℝ)*(env "a" + env "b"*Real.artanh (env "c"*t^n))^(p-1)*h

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem cothWeightedParts_p_binder (env : String → ℝ) (g : ∀ c ∈ rule8.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show rule8.conditions[0]! ∈ rule8.conditions by simp [rule8])
  have gp := g _ (show rule8.conditions[1]! ∈ rule8.conditions by simp [rule8])
  norm_num [rule8, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩

theorem rule8_real : rule8.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule8.conditions rule8.body rule8.result rule8.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := cothWeightedParts_p_binder env guards
  have hP := (intValue?_eq _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule8,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  rcases hm0 : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule8,Defined,eval,Interp.real,hm0] at hs
  have em := (intValue?_eq _ _).1 hm0
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have hS : intValue? (env "m" + env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en];push_cast;rfl)
  have mne := guards _ (show rule8.conditions[4]! ∈ rule8.conditions by simp [rule8])
  simp [rule8,Cond.Holds,Defined,eval,Interp.real] at mne
  have nonzero : env "m" + 1 ≠ 0 := by intro h; apply mne;linarith
  have nonzero' : (m:ℝ) + 1 ≠ 0 := by rwa [← em]
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) rule8.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n)⁻¹)
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [rule8,Defined,eval,Interp.real,hn,hP,hm0] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      have nz : env "c" * t^n ≠ 0 := by simp; tauto
      have q := (Toolkit.lp43HyperKernels_coth_deriv (Toolkit.hasDerivAt_const_mul_zpow n dn) nz (by simpa only [mul_inv_rev] using (show -1<(t^n)⁻¹*(env "c")⁻¹ by tauto)) (by simpa only [mul_inv_rev] using (show (t^n)⁻¹*(env "c")⁻¹<1 by tauto))).1
      convert q using 1;ring
    ·
      have nz : env "c" * t^n ≠ 0 := by simp; tauto
      exact (Toolkit.lp43HyperKernels_coth_deriv (Toolkit.hasDerivAt_const_mul_zpow n dn) nz (by simpa only [mul_inv_rev] using (show -1<(t^n)⁻¹*(env "c")⁻¹ by tauto)) (by simpa only [mul_inv_rev] using (show (t^n)⁻¹*(env "c")⁻¹<1 by tauto))).2
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule8,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [rule8,Defined,eval,Interp.real,hn,hP,hm,h2,hm0,hM,hS,Toolkit.real_zpow_two_mul] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rule8,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS] at h ⊢
    grind
  · have sr := slopes (rule8.integrals[0]!) (by simp [rule8])
    norm_num [rule8,Defined,eval,recEnv,Interp.real,hn,hP,hm,h2,hm0,hM,hS,Toolkit.real_zpow_two_mul] at sr ⊢
    have angle := Toolkit.hasDerivAt_affine_comp_zpow (env "a") (env "b") p hp ang
    simp only [mul_inv_rev] at angle
    have dmt : m<0 → t≠0 := by
      have h := source.self_of_nhds
      norm_num [rule8,Defined,eval,Interp.real,hm0,hn,hP] at h
      tauto
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) (((m:ℝ)+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (by by_cases z:t=0;exact Or.inr (by by_contra! h; exact dmt (by omega) z);exact Or.inl z) using 1
      push_cast
      simp
    apply (((dw.mul angle).mul_const (env "m"+1)⁻¹).add (sr.const_mul (env "b"*env "c"*env "n"*env "p"*(env "m"+1)⁻¹)).neg).congr_deriv
    rw [en,ep,em]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul] at *
    have h := Toolkit.weighted_slope t m n dmt dn
    field_simp [nonzero']
    linear_combination (norm := ring_nf) (env "b")*(env "c")*(p:ℝ)*(env "a" + env "b"*Real.artanh ((t^n)⁻¹*(env "c")⁻¹))^(p-1)*(1 + -((env "c")^2*(t^n)^2))⁻¹*h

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
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

theorem weighted (d t : ℝ) (m n : ℤ) (hd : d ≠ 0) (hm : m<0 → t≠0) (hn : n<0 → t≠0) :
    (n:ℝ)*(d*t)^(m+1)*t^(n-1) = (n:ℝ)*d*(d^n)⁻¹*(d*t)^(m+n) := by
  by_cases ht : t = 0
  · subst t
    have hm' : 0 ≤ m := by by_contra! h; exact hm h rfl
    have hn' : 0 ≤ n := by by_contra! h; exact hn h rfl
    rcases eq_or_ne n 0 with rfl | h
    · simp
    · simp [zero_zpow _ (show m+1 ≠ 0 by omega), zero_zpow _ (show m+n ≠ 0 by omega)]
  · rw [mul_zpow, mul_zpow, zpow_add₀ hd m 1, zpow_add₀ hd m n, zpow_one]
    have he := (zpow_add₀ ht (m+1) (n-1)).symm
    rw [show m+1+(n-1)=m+n by omega] at he
    have hdn := zpow_ne_zero n hd
    rw [← he]
    field_simp [hdn]

theorem inv_artanh {q t : ℝ} {u : ℝ → ℝ} {v : ℝ} (h : HasDerivAt u v t)
    (hq : u t = q) (nz : q≠0) (lo : -1<q⁻¹) (hi : q⁻¹<1) :
    HasDerivAt (fun x => Real.artanh (u x)⁻¹) ((1-q^2)⁻¹*v) t := by
  subst q
  apply ((RealDerivatives.artanh_strict lo hi).hasDerivAt.comp t (h.inv nz)).congr_deriv
  have h1 := Toolkit.nonpolar (Or.inr ⟨lo,hi⟩)
  have h2 := Toolkit.nonpolar (q:=(u t)⁻¹) (Or.inl ⟨lo,hi⟩)
  have flip : -1+(u t)^2 ≠ 0 := by intro hh; apply h1; linarith
  field_simp [nz, h1, h2]
  ring_nf
  field_simp [flip]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_2_r15 with non-degeneracy conditions (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r15_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10030
  description := "RUBI 7.3.2 #15"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#15"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real := by
  apply openDerivative rule19_nondegenerate.body (explicitPart rule19_nondegenerate.result) (rule19_nondegenerate.integrals[0]!).2
    (coefficient rule19_nondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    ruleNorm [rule19_nondegenerate, Defined, eval, Interp.real, hm] at h
  have gn := hc _ (show rule19_nondegenerate.conditions[0]! ∈ rule19_nondegenerate.conditions by simp [rule19_nondegenerate])
  obtain ⟨_,n,hn⟩ := gn
  change intValue? (env "n") = some n at hn
  have em := (intValue?_eq _ _).mp hm
  have en := (intValue?_eq _ _).mp hn
  have hp : intValue? (env "m"+1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hs : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
  have h2n : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have gd := hc _ (show rule19_nondegenerate.conditions[2]! ∈ rule19_nondegenerate.conditions by simp [rule19_nondegenerate])
  ruleNorm [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im, Cond.Holds] at gd
  have hdn := zpow_ne_zero n gd.1
  have hdom := hF.self_of_nhds
  ruleNorm [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at hdom
  have hmt : m<0 → t≠0 := by tauto
  have hnt : n<0 → t≠0 := by tauto
  have np (w : ℝ) (H : Defined Interp.real (Function.update env "x" w) rule19_nondegenerate.body) :
      1+ -(env "c"^2*w^(2*n)) ≠ 0 := by
    ruleNorm [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at H
    rw [Toolkit.real_zpow_two_mul]
    have hh := Toolkit.nonpolar (q:=env "c"*w^n) (Or.inl (by simpa [mul_inv_rev] using (show _ from H.2.2)))
    convert hh using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im]
    grind only
  · filter_upwards [hF] with w hw
    have nn := np w hw
    ruleNorm [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at hw ⊢
    grind only
  · have hpow := (hasDerivAt_zpow (m+1) (env "d"*t)
      (by by_cases h : m<0; exact Or.inl (mul_ne_zero gd.1 (hmt h)); exact Or.inr (by omega))).comp t ((hasDerivAt_id t).const_mul (env "d"))
    have hx := (hasDerivAt_zpow n t (by by_cases h : n<0; exact Or.inl (hnt h); exact Or.inr (by omega))).const_mul (env "c")
    have hAt := (RealDerivatives.artanh_strict (by tauto : -1<env "c"*t^n) (by tauto : env "c"*t^n<1)).hasDerivAt.comp t hx
    have hAng := (hAt.const_mul (env "b")).const_add (env "a")
    ruleNorm [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im]
    have dG := (hpow.mul hAng).mul_const ((env "m"+1)⁻¹*(env "d")⁻¹)
    simp only [Function.comp_def, Pi.mul_apply] at dG
    apply dG.congr_deriv
    have hw := weighted (env "d") t m n gd.1 hmt hnt
    rw [← en] at hw
    have hq := np t hF.self_of_nhds
    simp only [Int.cast_add, Int.cast_one, ← em, ← en,
      sub_eq_add_neg, mul_pow, ← Toolkit.real_zpow_two_mul]
    field_simp [gd.1,gd.2,hq,hdn] at hw ⊢
    clear * - hw
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_2_r16 with non-degeneracy conditions (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r16_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 14212
  description := "RUBI 7.3.2 #16"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real := by
  apply openDerivative rule20_nondegenerate.body (explicitPart rule20_nondegenerate.result) (rule20_nondegenerate.integrals[0]!).2
    (coefficient rule20_nondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    ruleNorm [rule20_nondegenerate, Defined, eval, Interp.real, hm] at h
  have gn := hc _ (show rule20_nondegenerate.conditions[0]! ∈ rule20_nondegenerate.conditions by simp [rule20_nondegenerate])
  obtain ⟨_,n,hn⟩ := gn
  change intValue? (env "n") = some n at hn
  have em := (intValue?_eq _ _).mp hm
  have en := (intValue?_eq _ _).mp hn
  have hp : intValue? (env "m"+1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hs : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
  have h2n : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have gd := hc _ (show rule20_nondegenerate.conditions[2]! ∈ rule20_nondegenerate.conditions by simp [rule20_nondegenerate])
  ruleNorm [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im, Cond.Holds] at gd
  have hdn := zpow_ne_zero n gd.1
  have hdom := hF.self_of_nhds
  ruleNorm [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at hdom
  have hmt : m<0 → t≠0 := by tauto
  have hnt : n<0 → t≠0 := by tauto
  have np (w : ℝ) (H : Defined Interp.real (Function.update env "x" w) rule20_nondegenerate.body) :
      1+ -(env "c"^2*w^(2*n)) ≠ 0 := by
    ruleNorm [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at H
    rw [Toolkit.real_zpow_two_mul]
    have hh := Toolkit.nonpolar (q:=env "c"*w^n) (Or.inr (by simpa [mul_inv_rev] using (show _ from H.2.2)))
    convert hh using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im]
    grind only
  · filter_upwards [hF] with w hw
    have nn := np w hw
    ruleNorm [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im] at hw ⊢
    grind only
  · have hpow := (hasDerivAt_zpow (m+1) (env "d"*t)
      (by by_cases h : m<0; exact Or.inl (mul_ne_zero gd.1 (hmt h)); exact Or.inr (by omega))).comp t ((hasDerivAt_id t).const_mul (env "d"))
    have hx := (hasDerivAt_zpow n t (by by_cases h : n<0; exact Or.inl (hnt h); exact Or.inr (by omega))).const_mul (env "c")
    have hnz : env "c"*t^n ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
    have hh : -1<(env "c"*t^n)⁻¹ ∧ (env "c"*t^n)⁻¹<1 := by simp only [mul_inv_rev]; tauto
    have hAt := inv_artanh hx rfl hnz hh.1 hh.2
    have hAng := (hAt.const_mul (env "b")).const_add (env "a")
    ruleNorm [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm, hn, hp, hs, h2n, i2, im]
    have dG := (hpow.mul hAng).mul_const ((env "m"+1)⁻¹*(env "d")⁻¹)
    simp only [Function.comp_def, mul_inv_rev, Pi.mul_apply] at dG
    apply dG.congr_deriv
    have hw := weighted (env "d") t m n gd.1 hmt hnt
    rw [← en] at hw
    have hq := np t hF.self_of_nhds
    simp only [Int.cast_add, Int.cast_one, ← em, ← en,
      sub_eq_add_neg, mul_pow, ← Toolkit.real_zpow_two_mul]
    field_simp [gd.1,gd.2,hq,hdn] at hw ⊢
    clear * - hw
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_1_r172 with non-degeneracy conditions (numerically checked) -/
def rule5_listRule172Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r172_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:172"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19634
  description := "RUBI 7.3.1 #172"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:172" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#172"

/-- integration.rubi_7_3_1_r173 with non-degeneracy conditions (numerically checked) -/
def rule6_listRule173Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r173_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:173"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19379
  description := "RUBI 7.3.1 #173"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:173" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#173"

/-- integration.rubi_7_3_2_r13 with non-degeneracy conditions (numerically checked) -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r13_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0)]
  priority := 14016
  description := "RUBI 7.3.2 #13"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:13" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#13"

/-- integration.rubi_7_3_2_r5 with non-degeneracy conditions (numerically checked) -/
def rule5_listRule5_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r5_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19313
  description := "RUBI 7.3.2 #5"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#5"

/-- integration.rubi_7_3_2_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_listRule6_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r6_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19057
  description := "RUBI 7.3.2 #6"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#6"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule5_listRule172Section7_3_1_nondegenerate_real : rule5_listRule172Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule5_listRule172Section7_3_1_nondegenerate.conditions
    rule5_listRule172Section7_3_1_nondegenerate.body rule5_listRule172Section7_3_1_nondegenerate.result rule5_listRule172Section7_3_1_nondegenerate.integrals
    rule5_listRule172Section7_3_1_nondegenerate.substs
  intro env hc t hF
  have hne : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule5_listRule172Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule5_listRule172Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_listRule172Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_listRule172Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq _ _).1 hkn
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_listRule172Section7_3_1_nondegenerate.body →
      (n < 0 → w ≠ 0) ∧ (-1 < env "c" * w ^ n ∧ env "c" * w ^ n < 1) ∧ w ≠ 0 := by
    intro w h
    simp [rule5_listRule172Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, hkn, Toolkit.intValue_real_neg_one, hk0] at h
    tauto
  obtain ⟨-, ⟨h1, h2⟩, ht0⟩ := hD t hF.self_of_nhds
  have htn : t ^ n ≠ 0 := zpow_ne_zero n ht0
  have hlin : ContinuousAt (fun u : ℝ => env "c" * u) (t ^ n) := by fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (t ^ n), (-1 < env "c" * u ∧ env "c" * u < 1) ∧ u ≠ 0 := by
    filter_upwards [hlin.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
      hlin.tendsto.eventually (isOpen_Iio.mem_nhds h2), eventually_ne_nhds htn] with u hu hv hw
    exact ⟨⟨hu, hv⟩, hw⟩
  have hsub : substAt Interp.real env rule5_listRule172Section7_3_1_nondegenerate.substs "x" "I1" t = t ^ n := by
    simp [rule5_listRule172Section7_3_1_nondegenerate, substAt, eval, Interp.real, hkn]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule5_listRule172Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rule5_listRule172Section7_3_1_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := hD w hw
      simpa [Defined, eval, Interp.real, hkn] using hw'.1
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, hk0, hu.1.1, hu.1.2, hu.2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule5_listRule172Section7_3_1_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule5_listRule172Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" * t ^ n)) ^ k * (t ^ n)⁻¹) (t ^ n) := by
        simpa [rule5_listRule172Section7_3_1_nondegenerate, substAt, List.lookup, eval, Interp.real, hkn, hkp, Toolkit.intValue_real_neg_one]
          using hΦ
      have hG : HasDerivAt (fun w : ℝ => w ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
        hasDerivAt_zpow n t (Or.inl ht0)
      have h := (hΦ'.comp t hG).const_mul (env "n")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule5_listRule172Section7_3_1_nondegenerate.integrals.map (·.1))
            rule5_listRule172Section7_3_1_nondegenerate.substs Φ "x" w) rule5_listRule172Section7_3_1_nondegenerate.result) =
          fun w => (env "n")⁻¹ * Φ "I1" (w ^ n) := by
        funext w
        simp [rule5_listRule172Section7_3_1_nondegenerate, substEnv, substAt, List.lookup, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rule5_listRule172Section7_3_1_nondegenerate, eval, Interp.real, hkp, hkn, Toolkit.intValue_real_neg_one]
      rw [zpow_sub_one₀ ht0]
      rw [hn] at hne ⊢
      field_simp

theorem rule5_listRule5_nondegenerate_real : rule5_listRule5_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule5_listRule5_nondegenerate.conditions
    rule5_listRule5_nondegenerate.body rule5_listRule5_nondegenerate.result rule5_listRule5_nondegenerate.integrals
    rule5_listRule5_nondegenerate.substs
  exact rule5_listRule172Section7_3_1_nondegenerate_real

theorem rule6_listRule173Section7_3_1_nondegenerate_real : rule6_listRule173Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule6_listRule173Section7_3_1_nondegenerate.conditions
    rule6_listRule173Section7_3_1_nondegenerate.body rule6_listRule173Section7_3_1_nondegenerate.result rule6_listRule173Section7_3_1_nondegenerate.integrals
    rule6_listRule173Section7_3_1_nondegenerate.substs
  intro env hc t hF
  have hne : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule6_listRule173Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule6_listRule173Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_listRule173Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_listRule173Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq _ _).1 hkn
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule6_listRule173Section7_3_1_nondegenerate.body →
      (n < 0 → w ≠ 0) ∧ env "c" * w ^ n ≠ 0 ∧
        (-1 < (env "c" * w ^ n)⁻¹ ∧ (env "c" * w ^ n)⁻¹ < 1) ∧ w ≠ 0 := by
    intro w h
    simp [rule6_listRule173Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, hkn, Toolkit.intValue_real_neg_one, hk0, mul_inv_rev] at h
    simp only [ne_eq, mul_eq_zero, not_or, mul_inv_rev]
    tauto
  obtain ⟨-, hct, ⟨h1, h2⟩, ht0⟩ := hD t hF.self_of_nhds
  have htn : t ^ n ≠ 0 := zpow_ne_zero n ht0
  have hinv : ContinuousAt (fun u : ℝ => (env "c" * u)⁻¹) (t ^ n) :=
    (continuousAt_const.mul continuousAt_id).inv₀ hct
  have hlin : ContinuousAt (fun u : ℝ => env "c" * u) (t ^ n) := by fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (t ^ n), env "c" * u ≠ 0 ∧
      (-1 < (env "c" * u)⁻¹ ∧ (env "c" * u)⁻¹ < 1) ∧ u ≠ 0 := by
    filter_upwards [hlin.tendsto.eventually (eventually_ne_nhds hct),
      hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
      hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2), eventually_ne_nhds htn] with u h0 hu hv hw
    exact ⟨h0, ⟨hu, hv⟩, hw⟩
  have hsub : substAt Interp.real env rule6_listRule173Section7_3_1_nondegenerate.substs "x" "I1" t = t ^ n := by
    simp [rule6_listRule173Section7_3_1_nondegenerate, substAt, eval, Interp.real, hkn]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule6_listRule173Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rule6_listRule173Section7_3_1_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := hD w hw
      simpa [Defined, eval, Interp.real, hkn] using hw'.1
    · rw [hsub]
      filter_upwards [hnear] with u hu
      have hu0 := hu.1
      simp only [ne_eq, mul_eq_zero, not_or] at hu0
      have hu1 := hu.2.1.1
      have hu2 := hu.2.1.2
      rw [mul_inv_rev] at hu1 hu2
      simp [Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, hk0, hu0.1, hu0.2, hu1, hu2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule6_listRule173Section7_3_1_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule6_listRule173Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" * t ^ n)⁻¹) ^ k * (t ^ n)⁻¹) (t ^ n) := by
        convert hΦ using 1 <;>
        simp [substAt, List.lookup, eval, Interp.real, hkn, hkp, Toolkit.intValue_real_neg_one,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have hG : HasDerivAt (fun w : ℝ => w ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
        hasDerivAt_zpow n t (Or.inl ht0)
      have h := (hΦ'.comp t hG).const_mul (env "n")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule6_listRule173Section7_3_1_nondegenerate.integrals.map (·.1))
            rule6_listRule173Section7_3_1_nondegenerate.substs Φ "x" w) rule6_listRule173Section7_3_1_nondegenerate.result) =
          fun w => (env "n")⁻¹ * Φ "I1" (w ^ n) := by
        funext w
        simp [rule6_listRule173Section7_3_1_nondegenerate, substEnv, substAt, List.lookup, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rule6_listRule173Section7_3_1_nondegenerate, eval, Interp.real, hkp, hkn, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
      rw [zpow_sub_one₀ ht0]
      rw [hn] at hne ⊢
      field_simp

theorem rule6_listRule6_nondegenerate_real : rule6_listRule6_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule6_listRule6_nondegenerate.conditions
    rule6_listRule6_nondegenerate.body rule6_listRule6_nondegenerate.result rule6_listRule6_nondegenerate.integrals
    rule6_listRule6_nondegenerate.substs
  exact rule6_listRule173Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule15_nondegenerate_real : rule15_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
    rule15_nondegenerate.result rule15_nondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hneg : env "n" < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpos : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq _ _).1 hkn
  have hk0 : ¬ k < 0 := by
    have : (1 : ℝ) < k := hp ▸ hpos
    have : (1 : ℤ) < k := by exact_mod_cast this
    omega
  have hn0 : n < 0 := by rw [hn] at hneg; exact_mod_cast hneg
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule15_nondegenerate.body →
      (m < 0 → w ≠ 0) ∧ w ≠ 0 ∧ (-1 < env "c" * w ^ n ∧ env "c" * w ^ n < 1) := by
    intro w h
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkn, hk0, hn0] at h
    tauto
  have hEq : ∀ w, eval Interp.real (Function.update env "x" w) rule15_nondegenerate.body =
      eval Interp.real (Function.update env "x" w) (rule15_nondegenerate.integrals.head!.2) := by
    intro w
    simp [rule15_nondegenerate, eval, Interp.real, hkm, hkp, hkn, ivn, Toolkit.intValue_real_neg_one]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := (hD w hw).2
    have hx : w ^ (-n) * (env "c")⁻¹ ≠ 0 := by
      have := zpow_ne_zero (-n) hB.1
      exact mul_ne_zero this (inv_ne_zero hcz)
    simp [Defined, eval, Interp.real, hkm, hkp, ivn, Toolkit.intValue_real_neg_one, hk0, hB.2.1, hB.2.2,
      hB.1, hcz, zpow_ne_zero n hB.1]
  · filter_upwards with w
    simp [rule15_nondegenerate, Defined]
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule15_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule15_nondegenerate.result) = Φ "I1" := by
      funext w
      simp [rule15_nondegenerate, eval, recEnv]
    rw [hfun]
    convert hΦ using 1
    simpa [rule15_nondegenerate] using hEq t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.3.2 #11: `artanh u` is half the difference of the logarithms of `1 + u` and `1 - u`. -/
theorem rule11_fractional_real : rule11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule11.conditions
    rule11.body rule11.result
      rule11.integrals
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, S7_3.ln_r, S7_3.lnD_r] at *
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hF
  have e : ∀ x, (-1 < c * x ^ n ∧ c * x ^ n < 1) →
      a + b * Real.log (1 + c * x ^ n) * 2⁻¹ + -(b * Real.log (1 + -(c * x ^ n)) * 2⁻¹) =
      a + b * Real.artanh (c * x ^ n) := by
    intro x h
    rw [S7_3.artanh_log h]
    ring
  refine ⟨⟨h1, ⟨⟨h2, h3.mono fun x h => by linarith [h.1]⟩, h2,
    h3.mono fun x h => by linarith [h.2]⟩, ?_⟩, fun Φ i => ?_⟩
  · filter_upwards [h3, h4] with x h h'
    rwa [e x h]
  · rwa [e t h3.self_of_nhds] at i

/-- 7.3.2 #12: `artanh u` is half the difference of the logarithms of `1 + u` and `1 - u`. -/
theorem rule12_fractional_real : rule12.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule12.conditions
    rule12.body rule12.result
      rule12.integrals
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, S7_3.ln_r, S7_3.lnD_r] at *
  obtain ⟨h1, ⟨⟨h2, h0⟩, h3⟩, h4⟩ := hF
  have c0 : c ≠ 0 := left_ne_zero_of_mul
    (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h0.self_of_nhds)
  have hn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined x (-n) ∧
      x ^ (-n) * c⁻¹ = (c * x ^ n)⁻¹ := by
    filter_upwards [h2] with x h
    have i := PowerAlg.real.mul_int x n (-1) h
    have en : n * ((-1 : ℤ) : ℝ) = -n := by
      push_cast
      ring
    rw [en] at i
    refine ⟨i.1, ?_⟩
    have j : x ^ (-n) = (x ^ n)⁻¹ := by simpa [Toolkit.real_pow_eq] using i.2
    rw [j, mul_inv, mul_comm]
  have e : ∀ x, (-1 < (c * x ^ n)⁻¹ ∧ (c * x ^ n)⁻¹ < 1) →
      a + b * Real.log (1 + (c * x ^ n)⁻¹) * 2⁻¹ +
        -(b * Real.log (1 + -(c * x ^ n)⁻¹) * 2⁻¹) = a + b * Real.artanh (c * x ^ n)⁻¹ := by
    intro x h
    rw [S7_3.artanh_log h]
    ring
  refine ⟨⟨h1, ⟨⟨⟨hn.mono fun x h => h.1, Or.inl c0⟩, ?_⟩, ⟨hn.mono fun x h => h.1, Or.inl c0⟩,
    ?_⟩, ?_⟩, fun Φ i => ?_⟩
  · filter_upwards [hn, h3] with x h h'
    rw [h.2]
    linarith [h'.1]
  · filter_upwards [hn, h3] with x h h'
    rw [h.2]
    linarith [h'.2]
  · filter_upwards [hn, h3, h4] with x h h' h''
    rwa [h.2, e x h']
  · rwa [hn.self_of_nhds.2, e t h3.self_of_nhds] at i

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.1 #172: rewriting as another integral. -/
theorem rubi731r172Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule5_listRule172Section7_3_1_nondegenerate.conditions
      rule5_listRule172Section7_3_1_nondegenerate.body rule5_listRule172Section7_3_1_nondegenerate.result
      rule5_listRule172Section7_3_1_nondegenerate.integrals rule5_listRule172Section7_3_1_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule5_listRule172Section7_3_1_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.arctanh (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (ic.arctanh_nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.arctanh (c * x)) p :=
    (((chain (f := fun x => c * x) (ic.arctanh_at _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2) ^ 2) = 1 + (-(c ^ 2 * W2 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rule5_listRule172Section7_3_1_nondegenerate_fractional_real : rule5_listRule172Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r172Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rule5_listRule172Section7_3_1_nondegenerate_fractional_complex : rule5_listRule172Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r172Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.1 #173: rewriting as another integral. -/
theorem rubi731r173Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule6_listRule173Section7_3_1_nondegenerate.conditions
      rule6_listRule173Section7_3_1_nondegenerate.body rule6_listRule173Section7_3_1_nondegenerate.result
      rule6_listRule173Section7_3_1_nondegenerate.integrals rule6_listRule173Section7_3_1_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule6_listRule173Section7_3_1_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.arctanh ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) p :=
    (((chain (f := fun x => (c * x)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rule6_listRule173Section7_3_1_nondegenerate_fractional_real : rule6_listRule173Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r173Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rule6_listRule173Section7_3_1_nondegenerate_fractional_complex : rule6_listRule173Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r173Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #5: rewriting as another integral. -/
theorem rubi732r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule5_listRule5_nondegenerate.conditions
      rule5_listRule5_nondegenerate.body rule5_listRule5_nondegenerate.result
      rule5_listRule5_nondegenerate.integrals rule5_listRule5_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule5_listRule5_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.arctanh (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (ic.arctanh_nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.arctanh (c * x)) p :=
    (((chain (f := fun x => c * x) (ic.arctanh_at _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2) ^ 2) = 1 + (-(c ^ 2 * W2 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rule5_listRule5_nondegenerate_fractional_real : rule5_listRule5_nondegenerate.HoldsF .real :=
  rubi732r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rule5_listRule5_nondegenerate_fractional_complex : rule5_listRule5_nondegenerate.HoldsF .complex :=
  rubi732r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.2 #6: rewriting as another integral. -/
theorem rubi732r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule6_listRule6_nondegenerate.conditions
      rule6_listRule6_nondegenerate.body rule6_listRule6_nondegenerate.result
      rule6_listRule6_nondegenerate.integrals rule6_listRule6_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule6_listRule6_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.arctanh ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) p :=
    (((chain (f := fun x => (c * x)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rule6_listRule6_nondegenerate_fractional_real : rule6_listRule6_nondegenerate.HoldsF .real :=
  rubi732r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rule6_listRule6_nondegenerate_fractional_complex : rule6_listRule6_nondegenerate.HoldsF .complex :=
  rubi732r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.2 #13: rewriting as another integral. -/
theorem rubi732r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body rule15_nondegenerate.result
      rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : ((P.pow x (n))⁻¹ * (c)⁻¹)⁻¹ = (c * P.pow x (n)) := by
    rw [mul_inv, inv_inv, inv_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬(P.pow x (n))⁻¹ = 0 ∧ ¬(c)⁻¹ = 0 ∨ P.powDefined ((P.pow x n)⁻¹ * c⁻¹)
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_of_closed_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
  rubi732r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF .complex :=
  rubi732r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.2 #15: rewriting as another integral. -/
theorem rubi732r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule19_nondegenerate.conditions
      rule19_nondegenerate.body rule19_nondegenerate.result
      rule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule19_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci, hbi] with x hba hbb hbc hbci hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbci0 := K.ne_of_closed_neg_one hbci
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((chain (f := fun v => c * P.pow v n)
    (ic.arctanh_at _ hbc.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbci hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (-(c * W5) ^ 2) = 1 + (-(c ^ 2 * W5 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W5 ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real :=
  rubi732r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem rule19_nondegenerate_fractional_complex : rule19_nondegenerate.HoldsF .complex :=
  rubi732r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

/-- 7.3.2 #16: rewriting as another integral. -/
theorem rubi732r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body rule20_nondegenerate.result
      rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi, hbi] with x hba hbb hbc hbd hbdi hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbdi0 := K.ne_of_closed_neg_one hbdi
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((chain (f := fun v => (c * P.pow v n)⁻¹)
    (ic.arctanh_at _ hbd.self_of_nhds) (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbd hbdi hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (-(c * W5)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W5 ^ 2))) * (-((c * W5) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W5 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W5 ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  rubi732r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  rubi732r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

/-- 7.3.2 #7: lowering `p` by 1. -/
theorem atanhWeightedParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule7.conditions
      rule7.body rule7.result
      rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_of_closed_neg_one hbci
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * P.pow v n)) hbd.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (ic.arctanh_at _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * P.pow t n)) p / (a + b * I.fn Op1.arctanh (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp4 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) p = W2 at *
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t (2 * n) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  have hfa1 : 1 + (-(c * W7) ^ 2) = 1 + (-(c ^ 2 * W7 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W7 ^ 2)) = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rule7_fractional_real : rule7.HoldsF .real :=
  atanhWeightedParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  atanhWeightedParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.2 #8: lowering `p` by 1. -/
theorem cothWeightedParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions
      rule8.body rule8.result
      rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * P.pow x n)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbdi] with x hba hbb hbc hbd hbe hbdi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbe0 := K.ne_zero _ _ hbe
    have hbdi0 := K.ne_of_closed_neg_one hbdi
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * P.pow v n)⁻¹))
    hbe.self_of_nhds (((chain (f := fun v => (c * P.pow v n)⁻¹) (ic.arctanh_at _ hbd.self_of_nhds)
    (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_inv (by grind))).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p / (a + b * I.fn Op1.arctanh
    ((c * P.pow t n)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp4 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t (2 * n) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  have hfa1 : 1 + (-(c * W7)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W7 ^ 2))) * (-((c * W7) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W7 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W7 ^ 2)) = zW at *
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz7
  grind

theorem rule8_fractional_real : rule8.HoldsF .real :=
  cothWeightedParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  cothWeightedParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 7.3.2 #16: rewriting as another integral. -/
theorem weightedCothPower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule16.conditions
      rule16.body rule16.result
      rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : (c * P.pow x (n))⁻¹ = ((P.pow x (n))⁻¹ * (c)⁻¹) := by
    rw [mul_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-((P.pow x n)⁻¹ * c⁻¹) ^ 2) = 0 ∨ P.powDefined
    (1 + (-((P.pow x n)⁻¹ * c⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  ring

theorem rule16_fractional_real : rule16.HoldsF .real :=
  weightedCothPower_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real
    OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  weightedCothPower_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- rubi732r19Old: rewriting as the same integral. -/
theorem rubi732r19Old_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule23_old.conditions
      rule23_old.body rule23_old.result
      rule23_old.integrals := by
  intro env _ t hF
  simp [rule23_old, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule23_old_fractional_real : rule23_old.HoldsF .real :=
  rubi732r19Old_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule23_old_fractional_complex : rule23_old.HoldsF .complex :=
  rubi732r19Old_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi732r20Old: rewriting as the same integral. -/
theorem rubi732r20Old_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule24_old.conditions
      rule24_old.body rule24_old.result
      rule24_old.integrals := by
  intro env _ t hF
  simp [rule24_old, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule24_old_fractional_real : rule24_old.HoldsF .real :=
  rubi732r20Old_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule24_old_fractional_complex : rule24_old.HoldsF .complex :=
  rubi732r20Old_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule9_old_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule9_old.x rule9_old.conditions rule9_old.body rule9_old.result
      rule9_old.integrals rule9_old.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) .power_self))))
    (.var rfl) (by decide))

theorem rule9_old_fractional_real : CRule.HoldsF rule9_old .real :=
  rule9_old_substF PowerCalc.real PowerAlg.real

theorem rule9_old_fractional_complex : CRule.HoldsF rule9_old .complex :=
  rule9_old_substF PowerCalc.complex PowerAlg.complex

theorem rule10_old_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule10_old.x rule10_old.conditions rule10_old.body rule10_old.result
      rule10_old.integrals rule10_old.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow (.app2 _ (.var rfl) .power_self)
    (.int _) (by decide))))) (.var rfl) (by decide))

theorem rule10_old_fractional_real : CRule.HoldsF rule10_old .real :=
  rule10_old_substF PowerCalc.real PowerAlg.real

theorem rule10_old_fractional_complex : CRule.HoldsF rule10_old .complex :=
  rule10_old_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S7_3_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_fractional_complex : OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1, OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_fractional_real : OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1, OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_real : OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1, OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_fractional_complex : OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1, OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_fractional_real : OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1, OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_real : OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1, OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_2.rule15_fractional_complex : OSR.Rubi.S7_3_2.rule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_2.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule15, OSR.Rubi.S7_3_2.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule15_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_2.rule15_fractional_real : OSR.Rubi.S7_3_2.rule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_2.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule15, OSR.Rubi.S7_3_2.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule15_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_2.rule15_real : OSR.Rubi.S7_3_2.rule15.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_2.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule15, OSR.Rubi.S7_3_2.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule15_nondegenerate_real

theorem OSR.Rubi.S7_3_2.rule19_listRule15_fractional_complex : OSR.Rubi.S7_3_2.rule19_listRule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_2.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_2.rule19_listRule15, OSR.Rubi.S7_3_2.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_2.rule19_listRule15])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule19_listRule15])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule19_listRule15])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_2.rule19_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_2.rule19_listRule15_fractional_real : OSR.Rubi.S7_3_2.rule19_listRule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_2.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_2.rule19_listRule15, OSR.Rubi.S7_3_2.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_2.rule19_listRule15])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule19_listRule15])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule19_listRule15])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_2.rule19_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_2.rule19_listRule15_real : OSR.Rubi.S7_3_2.rule19_listRule15.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_2.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_2.rule19_listRule15, OSR.Rubi.S7_3_2.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_2.rule19_listRule15])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule19_listRule15])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule19_listRule15])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_2.rule19_nondegenerate_real

theorem OSR.Rubi.S7_3_2.rule20_listRule16_fractional_complex : OSR.Rubi.S7_3_2.rule20_listRule16.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_2.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_2.rule20_listRule16, OSR.Rubi.S7_3_2.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_2.rule20_listRule16])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule20_listRule16])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule20_listRule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_2.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_2.rule20_listRule16_fractional_real : OSR.Rubi.S7_3_2.rule20_listRule16.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_2.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_2.rule20_listRule16, OSR.Rubi.S7_3_2.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_2.rule20_listRule16])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule20_listRule16])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule20_listRule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_2.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_2.rule20_listRule16_real : OSR.Rubi.S7_3_2.rule20_listRule16.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_2.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_2.rule20_listRule16, OSR.Rubi.S7_3_2.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_2.rule20_listRule16])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule20_listRule16])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_2.rule20_listRule16])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_2.rule20_nondegenerate_real

theorem OSR.Rubi.S7_3_2.rule5_listRule5_fractional_complex : OSR.Rubi.S7_3_2.rule5_listRule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule5_listRule5, OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_2.rule5_listRule5_fractional_real : OSR.Rubi.S7_3_2.rule5_listRule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule5_listRule5, OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_2.rule5_listRule5_real : OSR.Rubi.S7_3_2.rule5_listRule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule5_listRule5, OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule5_listRule172Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_2.rule6_listRule6_fractional_complex : OSR.Rubi.S7_3_2.rule6_listRule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule6_listRule6, OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_2.rule6_listRule6_fractional_real : OSR.Rubi.S7_3_2.rule6_listRule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule6_listRule6, OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_2.rule6_listRule6_real : OSR.Rubi.S7_3_2.rule6_listRule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_2.rule6_listRule6, OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_2.rule6_listRule173Section7_3_1_nondegenerate_real
