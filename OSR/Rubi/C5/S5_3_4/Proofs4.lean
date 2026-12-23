module

public import OSR.Toolkit.OffLogLaws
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
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseTangent
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_4

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- Two residuals eliminate or introduce a quadratic factor. At every
projected source point x and the quadratic polynomial are nonzero. -/
theorem rule102_real : rule102.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule102.conditions rule102.body rule102.result rule102.integrals
  intro env gs t source
  have eqn := gs _ (show rule102.conditions[0]! ∈ rule102.conditions by simp [rule102])
  have pi := gs _ (show rule102.conditions[1]! ∈ rule102.conditions by simp [rule102])
  have ltq := gs _ (show rule102.conditions[3]! ∈ rule102.conditions by simp [rule102])
  have mi := gs _ (show rule102.conditions[4]! ∈ rule102.conditions by simp [rule102])
  norm_num [rule102,Defined,eval,Interp.real,Cond.Holds] at eqn pi ltq mi
  obtain ⟨p,hp⟩ := pi
  obtain ⟨m,hm⟩ := mi
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rule102,Defined,eval,Interp.real,hq] at hs
  have em := (intValue?_eq _ _).1 hm
  have eq := (intValue?_eq _ _).1 hq
  have negq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(-2)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined Interp.real (Function.update env "x" z) rule102.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ env "d"+env "e"*z^2 ≠ 0 := by
    norm_num [rule102,Defined,eval,Interp.real,hq,hm,hp] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  have hd : env "d" ≠ 0 := by
    intro dz
    have ez : env "e"=0 := by simpa [dz] using eqn
    simp [dz,ez] at hQ
  have he : env "e" ≠ 0 := by
    intro ez
    simp [ez,hd,hc] at eqn
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule102,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [rule102,Defined,eval,Interp.real,hq,hp,hm,q1,m2] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rule102,Defined,eval,Interp.real,recEnv,he,hd]
  · have s₁ := slopes _ (show rule102.integrals[0]! ∈ rule102.integrals by simp [rule102])
    have s₂ := slopes _ (show rule102.integrals[1]! ∈ rule102.integrals by simp [rule102])
    norm_num [rule102,Defined,eval,Interp.real,recEnv,hm,hp,hq,q1,m2] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "e")⁻¹).add (s₂.const_mul (env "d"*(env "e")⁻¹)).neg).congr_deriv
    have qstep := zpow_add_one₀ hQ q
    have mstep : t^(m+(-2:ℤ) : ℤ)*t^2 = t^(m : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
      ring
    rw [qstep, ← mstep]
    field_simp [hd,he]
    ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule90_real : rule90.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule90.conditions rule90.body rule90.result rule90.integrals
  intro env gs t source
  have gE := gs _ (show rule90.conditions[0]! ∈ rule90.conditions by simp [rule90])
  norm_num [rule90,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=((env "c")^2*env "d") := by linarith
  have gp := gs _ (show rule90.conditions[1]! ∈ rule90.conditions by simp [rule90])
  norm_num [rule90,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule90,Defined,eval,Interp.real,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have gm := gs _ (show rule90.conditions[2]! ∈ rule90.conditions by simp [rule90])
  norm_num [rule90,Defined,eval,Interp.real,Cond.Holds] at gm
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule90,Defined,eval,Interp.real,hm,hp,hp1] at hs
  have em := (intValue?_eq _ _).1 hm
  have km : 1 < m := by exact_mod_cast (show (1:ℝ)<(m:ℝ) by rwa [←em])
  have hm1 : intValue? (env "m" + (-1))=some (m-1) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m-2) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule90.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [rule90,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := S5_3.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have qpos (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule90.body) : 0<env "d"+env "e"*z^2 := by
    norm_num [rule90,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2,Real.sqrt_ne_zero] at hz
    grind
  have pos := qpos t source.self_of_nhds
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  have mNZ : env "m"≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rule90,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule90,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2,hd,hc,mNZ,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule90,Defined,eval,Interp.real,recEnv,hp,hp1,hm,hm1,hm2,hd,hc,mNZ,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rule90.integrals[0]! ∈ rule90.integrals by simp [rule90])
    have s2 := slopes _ (show rule90.integrals[1]! ∈ rule90.integrals by simp [rule90])
    norm_num [rule90,Defined,eval,Interp.real,recEnv,hp,hp1,hm,hm1,hm2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w := (hasDerivAt_id' t).const_mul (env "f")
    have wP := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t w
    have first := ((((wP.const_mul ((env "f"))).mul rt).mul aP).mul_const (((env "c")^2*(env "d")*(env "m"))⁻¹))
    have ans := (first.add (s1.const_mul ((env "b")*(env "f")*(env "p")*((env "c")*(env "m"))⁻¹))).add (s2.const_mul (-(env "f")^2*((env "m")-1)*((env "c")^2*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←ep,←em]
      rw [show m + -2=m + -1 + -1 by ring]
      have w1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) m (by omega)
      have w2 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) (m-1) (by omega)
      simp only [sub_eq_add_neg] at w1 w2
      rw [w1,w2]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) p kp
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq
      rw [EE]
      field_simp [hc,ht,den,hr,hd,mNZ]
      ring_nf
      rw [sq]
      ring

theorem rule98_real : rule98.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule98.conditions rule98.body rule98.result rule98.integrals
  intro env gs t source
  have gE := gs _ (show rule98.conditions[0]! ∈ rule98.conditions by simp [rule98])
  norm_num [rule98,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=((env "c")^2*env "d") := by linarith
  have gp := gs _ (show rule98.conditions[1]! ∈ rule98.conditions by simp [rule98])
  norm_num [rule98,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule98,Defined,eval,Interp.real,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule98.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [rule98,Defined,eval,Interp.real,hp,hp1] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := S5_3.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have qpos (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule98.body) : 0<env "d"+env "e"*z^2 := by
    norm_num [rule98,Defined,eval,Interp.real,hp,hp1,Real.sqrt_ne_zero] at hz
    grind
  have pos := qpos t source.self_of_nhds
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rule98,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    norm_num [rule98,Defined,eval,Interp.real,hp,hp1,hd,hc,hz,dz] at h ⊢ ; grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule98,Defined,eval,Interp.real,recEnv,hp,hp1,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rule98.integrals[0]! ∈ rule98.integrals by simp [rule98])
    norm_num [rule98,Defined,eval,Interp.real,recEnv,hp,hp1] at s1  ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have iw := (hasDerivAt_id' t).inv ht
    have first := (((rt.neg.mul aP).mul iw).mul_const (env "d")⁻¹)
    have ans := first.add (s1.const_mul (-(env "b")*(env "c")*(env "p")))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg] ; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←ep]
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) p kp
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq
      rw [EE]
      field_simp [hc,ht,den,hr,hd]
      ring_nf
      rw [sq]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule78_real : rule78.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule78.conditions rule78.body rule78.result rule78.integrals
  intro env gs t source
  have g0 := gs _ (show rule78.conditions[0]! ∈ rule78.conditions by simp [rule78])
  norm_num [rule78,Defined,eval,Interp.real,Cond.Holds] at g0
  have g1 := gs _ (show rule78.conditions[1]! ∈ rule78.conditions by simp [rule78])
  norm_num [rule78,Defined,eval,Interp.real,Cond.Holds] at g1
  have g2 := gs _ (show rule78.conditions[2]! ∈ rule78.conditions by simp [rule78])
  norm_num [rule78,Defined,eval,Interp.real,Cond.Holds] at g2
  have g3 := gs _ (show rule78.conditions[3]! ∈ rule78.conditions by simp [rule78])
  norm_num [rule78,Defined,eval,Interp.real,Cond.Holds] at g3
  have EE : (env "e")=((env "c")^2*(env "d")) := by linarith
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rule78,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hq1 : intValue? (env "q" + (1))=some (q+(1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule78,Defined,eval,Interp.real,hm,hq,hq1] at hs
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m" + (-1))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule78,Defined,eval,Interp.real,hp,hq,hq1,hm,hm1,hm2] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p" + (-1))=some (p+(-1)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have hp2 : intValue? (env "p" + (-2))=some (p+(-2)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have kq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have bm : 1 < m := by
    have H : (env "m") ≥ 2 := by
      have Q0 : (q:ℝ)≤ -2 := by exact_mod_cast (show q≤ -2 by omega)
      linarith
    have HH : (m:ℝ)>1 := by linarith
    exact_mod_cast HH
  have NZ : (env "m") ≠ 0 := by
    have v : (1:ℝ)<(m:ℝ) := by exact_mod_cast bm
    linarith
  have EQ : (env "q")=-((env "m")+2)/2 := by linarith
  have bp : 1 < p := by exact_mod_cast (show (1:ℝ)<(p:ℝ) by rwa [←ep])
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule78.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [rule78,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := S5_3.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have base : ((env "d")+(env "e")*t^2)≠0 := by
    have hs := source.self_of_nhds
    norm_num [rule78,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rule78,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule78,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2,NZ,hd,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule78,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2,hp,hp1,hp2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rule78.integrals[0]! ∈ rule78.integrals by simp [rule78])
    have s2 := slopes _ (show rule78.integrals[1]! ∈ rule78.integrals by simp [rule78])
    norm_num [rule78,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have q1 := (hasDerivAt_zpow (q+1) ((env "d")+(env "e")*t^2) (Or.inl base)).comp t qSlope
    have w1 := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have w0 := (hasDerivAt_zpow m ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have aP1 := (hasDerivAt_zpow (p-1) ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have first := (((w0.const_mul (-(env "b")*(env "p"))).mul q1).mul aP1).mul_const ((env "c")*(env "d")*(env "m")^2)⁻¹
    have second := (((w1.const_mul (-(env "f"))).mul q1).mul aP).mul_const ((env "c")^2*(env "d")*(env "m"))⁻¹
    have ans := ((first.add second).add (s1.const_mul (-(env "b")^2*(env "p")*((env "p")-1)*((env "m")^2)⁻¹))).add (s2.const_mul ((env "f")^2*((env "m")-1)*((env "c")^2*(env "d")*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←em,←ep]
      have wA := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) m (by omega)
      have wB := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) (m-1) (by omega)
      have qA := zpow_add_one₀ base q
      simp only [sub_eq_add_neg] at wA wB
      rw [show m + -2 = m + -1 + -1 by ring,wA,wB,qA]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      simp only [show q+1 + -1=q by ring]
      generalize ((env "d")+(env "e")*t^2)^q = V
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) p (by omega)
      have a2 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (p-1) (by omega)
      simp only [sub_eq_add_neg] at a1 a2
      rw [show p + -2 = p + -1 + -1 by ring,a1,a2]
      generalize ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))^(p + -1 + -1) = R
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,NZ,hd]
      rw [EQ]
      ring_nf

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule100_real : rule100.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule100.conditions rule100.body rule100.result rule100.integrals
  intro env gs t source
  have g0 := gs _ (show rule100.conditions[0]! ∈ rule100.conditions by simp [rule100])
  norm_num [rule100,Defined,eval,Interp.real,Cond.Holds] at g0
  have g1 := gs _ (show rule100.conditions[1]! ∈ rule100.conditions by simp [rule100])
  norm_num [rule100,Defined,eval,Interp.real,Cond.Holds] at g1
  have g2 := gs _ (show rule100.conditions[2]! ∈ rule100.conditions by simp [rule100])
  norm_num [rule100,Defined,eval,Interp.real,Cond.Holds] at g2
  have EE : (env "e")=((env "c")^2*(env "d")) := by linarith
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule100,Defined,eval,Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m" + (1))=some (m+(1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (2))=some (m+(2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule100,Defined,eval,Interp.real,hp,hm,hm1,hm2] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p" + (-1))=some (p+(-1)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have bm : m < -1 := by exact_mod_cast (show (m:ℝ) < -1 by rwa [←em])
  have NZ : (env "m")+1 ≠ 0 := by linarith
  have bp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule100.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [rule100,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := S5_3.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have pos : 0 < ((env "d")+(env "e")*t^2) := by
    have hs := source.self_of_nhds
    norm_num [rule100,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1,Real.sqrt_ne_zero] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hf : (env "f")≠0 := by
    have hs := source.self_of_nhds
    norm_num [rule100,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1] at hs
    grind
  have nzW := mul_ne_zero hf ht
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rule100,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule100,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1,NZ,hd,hc,hf,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule100,Defined,eval,Interp.real,recEnv,hm,hm1,hm2,hp,hp1,NZ,hd,hc,hf,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rule100.integrals[0]! ∈ rule100.integrals by simp [rule100])
    have s2 := slopes _ (show rule100.integrals[1]! ∈ rule100.integrals by simp [rule100])
    norm_num [rule100,Defined,eval,Interp.real,recEnv,hm,hm1,hm2,hp,hp1] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w1 := (hasDerivAt_zpow (m+1) ((env "f")*t) (Or.inl nzW)).comp t wSlope
    have first := ((w1.mul rt).mul aP).mul_const ((env "d")*(env "f")*((env "m")+1))⁻¹
    have ans := (first.add (s1.const_mul ((env "b")*(env "c")*(env "p")*((env "f")*((env "m")+1))⁻¹))).add (s2.const_mul (-(env "c")^2*((env "m")+2)*((env "f")^2*((env "m")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←em,←ep]
      have wA := zpow_add_one₀ nzW m
      have wB := zpow_add_one₀ nzW (m+1)
      rw [show m+2=(m+1)+1 by ring,wB,wA]
      simp only [show m+1 + -1=m by ring]
      generalize ((env "f")*t)^m = U
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹)) p (by omega)
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq ⊢
      field_simp [hc,ht,den,NZ,hd,hf,hr]
      ring_nf
      rw [sq]
      ring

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
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts OSR.NextInv Filter Topology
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

theorem nextInv534R81_readNegPred : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_4_r81 with non-degeneracy conditions (numerically checked) -/
def rule89_nondegenerate : CRule where
  id := "integration.rubi_5_3_4_r81_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "p")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0)]
  priority := 9708
  description := "RUBI 5.3.4 #81"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:81" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#81"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts OSR.NextInv Filter Topology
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
attribute [local simp] _root_.OSR.Rubi.S5_3_4.nextInv534R81_readNegPred

set_option maxHeartbeats 2000000 in
theorem rule89_nondegenerate_real : rule89_nondegenerate.Holds .real := by
  refine antiderivRec_open2 Calc.real rule89_nondegenerate.body (explicitPart (explicitPart rule89_nondegenerate.result))
    ((rule89_nondegenerate.integrals[0]!).2) ((rule89_nondegenerate.integrals[1]!).2)
    (coefficient (explicitPart rule89_nondegenerate.result)) (coefficient rule89_nondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rule89_nondegenerate, Defined, eval, Interp.real, hm] at hh
  have em := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rule89_nondegenerate, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, em, ep] at g3
  have hDom := hF.self_of_nhds
  invSimp [rule89_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, Real.sqrt_eq_zero', em, ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hfact : env "d"+env "e"*t^2 = env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have hD : 1+(env "c")^2*t^2≠0 := by positivity
  have hD' : 1+(env "c"*t)^2≠0 := by positivity
  have hmpos : 1<km := by exact_mod_cast g2
  have hppos : 0<kp := by exact_mod_cast g1
  have hR : 0 < env "d"+env "e"*t^2 := by grind -ring
  have hR0 := (Real.sqrt_pos.2 hR).ne'
  have hRsq := Real.sq_sqrt hR.le
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rule89_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, Real.sqrt_eq_zero', em, ep]
  case refine_9 =>
    have hx1 : (env "f"*t)^(km-1) = (env "f"*t)^(km-2)*(env "f"*t) := by
      convert Toolkit.real_zpow_add_one_of (x:=(env "f"*t)) (m:=km-2) (by omega) using 2; omega
    rw [predPower (x:=(env "f"*t)) (k:=km) (by omega), hx1, predPower (x:=(env "a"+env "b"*Real.arctan (env "c"*t))) (k:=kp) (by omega)]
    simp only [show km + -2 = km-2 by omega]
    generalize hP : (env "f"*t)^(km-2)=P
    generalize (env "a"+env "b"*Real.arctan (env "c"*t))^(kp-1)=U
    generalize (env "a"+env "b"*Real.arctan (env "c"*t))=V
    generalize (Real.sqrt (env "d"+env "e"*t^2))=R at hR0 hRsq ⊢
    field_simp [*]
    rw [g0] at hRsq ⊢
    ring_nf
    have hP' : (env "f"*t)^(-2+km)=P := by rw [show -2+km=km-2 by omega,hP]
    invSimp [hRsq, hP']
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_4_r73 with non-degeneracy conditions (numerically checked) -/
def rule81_nondegenerate : CRule where
  id := "integration.rubi_5_3_4_r73_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9706
  description := "RUBI 5.3.4 #73"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:73" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#73"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule81_nondegenerate_real : rule81_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule81_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rule81_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule81_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule81_nondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rule81_nondegenerate, Interp.real, Defined, eval, hq] at h
  have eq := (intValue?_eq _ _).mp hq
  have idx0 : intValue? ((((m:ℝ) + 1) + -1) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((((q:ℝ) + 1) + -1) : ℝ) = some (q) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + 1) : ℝ) = some (m + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((p:ℝ) + (-1*1)) : ℝ) = some (p - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (((q:ℝ) + 1) : ℝ) = some (q + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx13 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx14 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx15 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx16 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16
  have guard0 := hcs (rule81_nondegenerate.conditions[0]!) (by simp [rule81_nondegenerate])
  norm_num [rule81_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard0
  have guard1 := hcs (rule81_nondegenerate.conditions[1]!) (by simp [rule81_nondegenerate])
  norm_num [rule81_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard1
  have guard2 := hcs (rule81_nondegenerate.conditions[2]!) (by simp [rule81_nondegenerate])
  norm_num [rule81_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard2
  have bound2 : 0 < p := by nextBound guard2
  have guard3 := hcs (rule81_nondegenerate.conditions[3]!) (by simp [rule81_nondegenerate])
  norm_num [rule81_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard3
  have guard4 := hcs (rule81_nondegenerate.conditions[4]!) (by simp [rule81_nondegenerate])
  norm_num [rule81_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard4
  have intGuard1 : (m + 2*q + 3 : ℤ) = 0 := by exact_mod_cast guard1
  have intGuard3 : (m : ℤ) ≠ -1 := by exact_mod_cast guard3
  have h0 := hF.self_of_nhds
  norm_num [rule81_nondegenerate, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule81_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "f" * t) ≠ 0 ∨ 0 ≤ m := by nextDom
  have power0_1 : (env "f" * t)^(m + (1)) = (env "f" * t)^m * (env "f" * t)^1 := by
    exact (congrArg (fun exponent : ℤ => (env "f" * t)^exponent)
      (show (m + (1)) = m+(1:ℕ) by omega)).trans (TrigPower.shift (env "f" * t) m 1 dom0)
  try simp only [power0_1]
  generalize (env "f" * t)^m = W0
  have dom1 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power1_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (TrigPower.shift (env "d" + (env "e" * (t^2))) q 1 dom1)
  try simp only [power1_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W1
  have dom2 : (env "a" + (env "b" * (Real.arctan (env "c" * t)))) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power2_1 : (env "a" + (env "b" * (Real.arctan (env "c" * t))))^p = (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-1)) * (env "a" + (env "b" * (Real.arctan (env "c" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (env "c" * t))))^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.arctan (env "c" * t)))) (p + (-1)) 1 dom2)
  try simp only [power2_1]
  generalize (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-1)) = W2
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_4_r74 with non-degeneracy conditions (numerically checked) -/
def rule82_nondegenerate : CRule where
  id := "integration.rubi_5_3_4_r74_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15618
  description := "RUBI 5.3.4 #74"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:74" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#74"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule82_nondegenerate_real : rule82_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule82_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rule82_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule82_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule82_nondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rule82_nondegenerate, Interp.real, Defined, eval, hq] at h
  have eq := (intValue?_eq _ _).mp hq
  have idx0 : intValue? ((((m:ℝ) + 1) + -1) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((((q:ℝ) + 1) + -1) : ℝ) = some (q) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + 1) : ℝ) = some (m + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((p:ℝ) + (-1*1)) : ℝ) = some (p - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (((q:ℝ) + 1) : ℝ) = some (q + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx13 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx14 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx15 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx16 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16
  have guard0 := hcs (rule82_nondegenerate.conditions[0]!) (by simp [rule82_nondegenerate])
  norm_num [rule82_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard0
  have guard1 := hcs (rule82_nondegenerate.conditions[1]!) (by simp [rule82_nondegenerate])
  norm_num [rule82_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard1
  have guard2 := hcs (rule82_nondegenerate.conditions[2]!) (by simp [rule82_nondegenerate])
  norm_num [rule82_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard2
  have bound2 : 0 < p := by nextBound guard2
  have guard3 := hcs (rule82_nondegenerate.conditions[3]!) (by simp [rule82_nondegenerate])
  norm_num [rule82_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard3
  have guard4 := hcs (rule82_nondegenerate.conditions[4]!) (by simp [rule82_nondegenerate])
  norm_num [rule82_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard4
  have intGuard1 : (m + 2*q + 3 : ℤ) = 0 := by exact_mod_cast guard1
  have intGuard3 : (m : ℤ) ≠ -1 := by exact_mod_cast guard3
  have invDenom : 1+(t⁻¹*(env "c")⁻¹)^2 ≠ 0 := by positivity
  have h0 := hF.self_of_nhds
  norm_num [rule82_nondegenerate, Defined, eval, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule82_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "f" * t) ≠ 0 ∨ 0 ≤ m := by nextDom
  have power0_1 : (env "f" * t)^(m + (1)) = (env "f" * t)^m * (env "f" * t)^1 := by
    exact (congrArg (fun exponent : ℤ => (env "f" * t)^exponent)
      (show (m + (1)) = m+(1:ℕ) by omega)).trans (TrigPower.shift (env "f" * t) m 1 dom0)
  try simp only [power0_1]
  generalize (env "f" * t)^m = W0
  have dom1 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power1_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (TrigPower.shift (env "d" + (env "e" * (t^2))) q 1 dom1)
  try simp only [power1_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W1
  have dom2 : (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹)))) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power2_1 : (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^p = (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^(p + (-1)) * (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹)))) (p + (-1)) 1 dom2)
  try simp only [power2_1]
  generalize (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^(p + (-1)) = W2
  field_simp [*]
  grobner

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

theorem rule97_real : rule97.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule97.conditions rule97.body rule97.result rule97.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have he : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rule97])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule97, Defined, eval, Interp.real, hk, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hk
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule97])
    simp [Cond.Holds, Defined, eval, Interp.real, h_p] at h
    exact_mod_cast h
  have ep : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule97.body →
      0 < (env "d" + env "e" * w ^ 2) ∧ w ≠ 0 := by
    intro w h
    simp [rule97, Defined, eval, Interp.real, hk, i2, im1, show ¬ k < 0 by omega] at h
    exact ⟨lt_of_le_of_ne h.1 (fun h0 => h.2.2 (by rw [← h0, Real.sqrt_zero])), h.2.1⟩
  obtain ⟨hQ, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule97, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hs := Real.sqrt_ne_zero'.2 (hb.1)
    have hle := (hb.1).le
    simp [Defined, eval, Interp.real, hk, i2, im1, ep, ep', show ¬ k - 1 < 0 by omega]
    first | done | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.1).le
    simp [rule97, Defined, eval, recEnv, Interp.real, hk, i2, im1, show ¬ k < 0 by omega, hd0]
    first | done | tauto | (trace_state; sorry)
  · simp only [rule97, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.arctan (env "c" * t)) ^ (k - 1) * (t * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ using 1; simp [eval, Interp.real, hk, i2, im1, ep, ep']
    have hfun : (fun w => eval Interp.real (recEnv env (rule97.integrals.map (·.1)) Φ "x" w) rule97.result) =
        fun w => -1 * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.arctan (env "c" * w)) ^ k * (env "d" * w)⁻¹ + env "b" * env "c" * env "p" * Φ "I1" w := by
      funext w; simp [rule97, eval, recEnv, Interp.real, hk, i2, im1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule97.body = (env "a" + env "b" * Real.arctan (env "c" * t)) ^ k * (t ^ 2 * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule97, eval, Interp.real, hk, i2, im1]
    rw [hfun, hEF]
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Real.hasDerivAt_arctan' _).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hdx := ((hasDerivAt_id t).const_mul (env "d")).inv (mul_ne_zero hd0 ht0)
    refine ((((hq.const_mul (-1)).mul hMk).mul hdx).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one]
    have hD1 : (1 + (env "c" * t) ^ 2) ≠ 0 := (by positivity)
    have hD1' : (1 + env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 + env "c" ^ 2 * t ^ 2) = (1 + (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.arctan (env "c" * t)) ^ k = (env "a" + env "b" * Real.arctan (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.arctan (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring, h_p]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.arctan (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (env "c" ^ 2 * env "d") * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 + (env "c" * t) ^ 2) := by
      rw [eq_div_iff hD1]; linear_combination -hq2
    rw [hd]
    field_simp
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule99_real : rule99.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule99.conditions rule99.body rule99.result rule99.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have he : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rule99])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule99, Defined, eval, Interp.real, hk, i2, im1] at h
  rcases hkm : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule99, Defined, eval, Interp.real, hk, hkm, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hk
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hkm
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule99])
    simp [Cond.Holds, Defined, eval, Interp.real, h_p] at h
    exact_mod_cast h
  have hkm0 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule99])
    simp [Cond.Holds, Defined, eval, Interp.real, h_m] at h
    exact_mod_cast h
  have hm1 : (km : ℝ) + 1 ≠ 0 := by
    have : (km + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hm1' : env "m" + 1 ≠ 0 := by rw [h_m]; exact hm1
  have ep : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (km + 2) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule99.body →
      0 < (env "d" + env "e" * w ^ 2) ∧ env "f" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rule99, Defined, eval, Interp.real, hk, hkm, i2, im1, show ¬ k < 0 by omega, show km < 0 by omega] at h
    have hsq : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    have hle : 0 ≤ (env "d" + env "e" * w ^ 2) := by tauto
    have hlt : 0 < (env "d" + env "e" * w ^ 2) := lt_of_le_of_ne hle (fun h0 => hsq (by rw [← h0, Real.sqrt_zero]))
    first | tauto | (trace_state; sorry)
  obtain ⟨hQ, hf0, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule99, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hs := Real.sqrt_ne_zero'.2 (hb.1)
      have hle := (hb.1).le
      simp [Defined, eval, Interp.real, hk, i2, im1, ep, ep', em1, em2, show ¬ k - 1 < 0 by omega, show ¬ k < 0 by omega]
      first | done | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.1).le
    simp [rule99, Defined, eval, recEnv, Interp.real, hk, i2, im1, em1, show ¬ k < 0 by omega, hd0, hm1']
    first | done | tauto | (trace_state; sorry)
  · simp only [rule99, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (km + 1) * (env "a" + env "b" * Real.arctan (env "c" * t)) ^ (k - 1) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ1 using 1; simp [eval, Interp.real, hk, i2, im1, ep, ep', em1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (km + 2) * (env "a" + env "b" * Real.arctan (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ2 using 1; simp [eval, Interp.real, hk, i2, im1, em2]
    have hfun : (fun w => eval Interp.real (recEnv env (rule99.integrals.map (·.1)) Φ "x" w) rule99.result) =
        fun w => (env "f" * w) ^ (km + 1) * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.arctan (env "c" * w)) ^ k * (env "d" * env "f" * (env "m" + 1))⁻¹
          + -1 * env "b" * env "c" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w
          + -1 * env "c" ^ 2 * (env "m" + 2) * (env "f" ^ 2 * (env "m" + 1))⁻¹ * Φ "I2" w := by
      funext w; simp [rule99, eval, recEnv, Interp.real, hk, i2, im1, em1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule99.body = (env "f" * t) ^ km * (env "a" + env "b" * Real.arctan (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule99, eval, Interp.real, hk, hkm, i2, im1]
    rw [hfun, hEF]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hfx : HasDerivAt (fun w => env "f" * w) (env "f") t := by
      simpa using (hasDerivAt_id t).const_mul (env "f")
    have hM := (((Real.hasDerivAt_arctan' _).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hX := (hasDerivAt_zpow (km + 1) _ (Or.inl hft)).comp t hfx
    refine (((((hX.mul hq).mul hMk).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one, add_sub_cancel_right]
    have hD1 : (1 + (env "c" * t) ^ 2) ≠ 0 := (by positivity)
    have hD1' : (1 + env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 + env "c" ^ 2 * t ^ 2) = (1 + (env "c" * t) ^ 2) by ring]; exact hD1
    have hD1'' : (1 + t ^ 2 * env "c" ^ 2) ≠ 0 := by rw [show (1 + t ^ 2 * env "c" ^ 2) = (1 + (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.arctan (env "c" * t)) ^ k = (env "a" + env "b" * Real.arctan (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.arctan (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring,
      zpow_add₀ hft km 2, zpow_add_one₀ hft km, h_p, h_m]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.arctan (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    generalize (env "f" * t) ^ km = X
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (env "c" ^ 2 * env "d") * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 + (env "c" * t) ^ 2) := by
      rw [eq_div_iff hD1]; linear_combination -hq2
    rw [hd]
    push_cast
    have hm1x : 1 + (km : ℝ) ≠ 0 := by rw [add_comm]; exact hm1
    field_simp
    first | ring1 | (push_cast; ring1) | (simp only [Int.cast_add, Int.cast_one]; ring1) | (trace_state; sorry)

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #89: lowering `p` by 1. -/
theorem rubi534r89_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule97.conditions
      rule97.body rule97.result
      rule97.integrals := by
  intro env hcs t hF
  simp [rule97, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hba.mono fun x h => Or.inl (atc.ne _ h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨ P.powDefined
    (x * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬x = 0 ∨ P.powDefined (d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbc.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (atc.arctan _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbai hd1 h1 hp1
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.arctan (c * t) = z2 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z2 = z2 at *
  have hbda_t : t ≠ 0 := by
    rintro rfl
    simp at hbda0
  field_simp
  subst hz2
  grind

theorem rule97_fractional_real : rule97.HoldsF .real :=
  rubi534r89_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real ArctanCalc.real
    OrdCalc.real

/-- 5.3.4 #91: splitting into two integrals. -/
theorem rubi534r91_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule99.conditions
      rule99.body rule99.result
      rule99.integrals := by
  intro env hcs t hF
  simp [rule99, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hl1, hn1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbd.self_of_nhds hbeu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.arctan (c * t) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule99_fractional_real : rule99.HoldsF .real :=
  rubi534r91_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real ArctanCalc.real
    OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 5.3.4 #73: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi534r73Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule81_nondegenerate.conditions
      rule81_nondegenerate.body rule81_nondegenerate.result
      rule81_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule81_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan (c * v)) hbd.self_of_nhds
    (((chain (f := fun v => c * v) (atc.arctan _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W4 at *
  generalize P.pow (f * t) (m + 1) = W5 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W6 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z1 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rule81_nondegenerate_fractional_real : rule81_nondegenerate.HoldsF .real :=
  rubi534r73Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

/-- 5.3.4 #74: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi534r74Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule82_nondegenerate.conditions
      rule82_nondegenerate.body rule82_nondegenerate.result
      rule82_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule82_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, he2, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbe.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W4 at *
  generalize P.pow (f * t) (m + 1) = W5 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W6 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz7
  grind

theorem rule82_nondegenerate_fractional_real : rule82_nondegenerate.HoldsF .real :=
  rubi534r74Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

/-- 5.3.4 #81: splitting into two integrals. -/
theorem rubi534r81Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule89_nondegenerate.conditions
      rule89_nondegenerate.body rule89_nondegenerate.result
      rule89_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule89_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.arctan (c * t) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  field_simp
  subst hz3
  grind

theorem rule89_nondegenerate_fractional_real : rule89_nondegenerate.HoldsF .real :=
  rubi534r81Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real ArctanCalc.real
    OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 5.3.4 #78: splitting into two integrals. -/
theorem cotPowerBalance_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule78.conditions
      rule78.body rule78.result
      rule78.integrals := by
  intro env hcs t hF
  simp [rule78, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, he2, hl1, hl2⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-2)) :=
    hbe.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬m ^ 2 = 0 := by grind
  have hg4 : ¬c ^ 2 = 0 := by grind
  have hg5 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((((K.hasDerivAt_comp' (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + c ^ 2 * d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd4.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd5.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + c ^ 2 * d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbe.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_neg)).fun_add ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 2 := by
    rw [K.pow_shift hbe0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp3 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp5 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize P.pow (f * t) (m + (-2)) = W7 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W8 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz7 : a + b * z1 = z7 at *
  field_simp
  subst hz7
  grind

theorem rule78_fractional_real : rule78.HoldsF .real :=
  cotPowerBalance_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 5.3.4 #90: splitting into two integrals. -/
theorem cotRootWeight_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule90.conditions
      rule90.body rule90.result
      rule90.integrals := by
  intro env hcs t hF
  simp [rule90, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬m = 0 := by grind
  have hg4 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbe.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbd.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbci hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z2 = z6 at *
  field_simp
  subst hz6
  grind

theorem rule90_fractional_real : rule90.HoldsF .real :=
  cotRootWeight_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real ArctanCalc.real
    OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 5.3.4 #98: lowering `p` by 1. -/
theorem cotRootInverse_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule98.conditions
      rule98.body rule98.result
      rule98.integrals := by
  intro env hcs t hF
  simp [rule98, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨hbea0, hbeb0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨ P.powDefined
    (x * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbbi] with x hba hbb hbc hbd hbe hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬x = 0 ∨ P.powDefined (d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbbi] with x hba hbb hbc hbd hbe hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbc.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbbi hd1 h1 hp1
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z2 = z5 at *
  have hbea_t : t ≠ 0 := by
    rintro rfl
    simp at hbea0
  field_simp
  subst hz5
  grind

theorem rule98_fractional_real : rule98.HoldsF .real :=
  cotRootInverse_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real ArctanCalc.real
    OrdCalc.real

/-- 5.3.4 #100: splitting into two integrals. -/
theorem cotRootRaise_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule100.conditions
      rule100.body rule100.result
      rule100.integrals := by
  intro env hcs t hF
  simp [rule100, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, ho1, hl1, hn1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbe.self_of_nhds hbfu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbd.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbci hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z2 = z6 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rule100_fractional_real : rule100.HoldsF .real :=
  cotRootRaise_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real ArctanCalc.real
    OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 5.3.4 #102: splitting into two integrals. -/
theorem cotLowerTwo_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule102.conditions
      rule102.body rule102.result
      rule102.integrals := by
  intro env hcs t hF
  simp [rule102, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hi1, hi2, hl1, hi3, hl2, hn1⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬(c ^ 2 * d) = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-2)) = P.pow t m / t ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow t (m + (-2)) = W4 at *
  generalize P.pow t m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz7 : a + b * z1 = z7 at *
  field_simp
  subst hz7
  grind

theorem rule102_fractional_real : rule102.HoldsF .real :=
  cotLowerTwo_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.4 #77: rewriting as the same integral. -/
theorem rubi534r77_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule85.conditions
      rule85.body rule85.result
      rule85.integrals := by
  intro env hcs t hF
  simp [rule85, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule85_fractional_real : rule85.HoldsF .real :=
  rubi534r77_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule85_fractional_complex : rule85.HoldsF .complex :=
  rubi534r77_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.4 #78: rewriting as the same integral. -/
theorem rubi534r78_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule86.conditions
      rule86.body rule86.result
      rule86.integrals := by
  intro env hcs t hF
  simp [rule86, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule86_fractional_real : rule86.HoldsF .real :=
  rubi534r78_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule86_fractional_complex : rule86.HoldsF .complex :=
  rubi534r78_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 5.3.4 #79: splitting into two integrals. -/
theorem rubi534r79_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule87.conditions
      rule87.body rule87.result
      rule87.integrals := by
  intro env hcs t hF
  simp [rule87, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hi1, ho2, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = P.pow (d + c ^ 2 * d * t ^ 2) q /
    (d + c ^ 2 * d * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rule87_fractional_real : rule87.HoldsF .real :=
  rubi534r79_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

/-- 5.3.4 #80: splitting into two integrals. -/
theorem rubi534r80_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule88.conditions
      rule88.body rule88.result
      rule88.integrals := by
  intro env hcs t hF
  simp [rule88, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1, hi1, ho2, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = P.pow (d + c ^ 2 * d * t ^ 2) q /
    (d + c ^ 2 * d * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz7 : a + b * z1 = z7 at *
  field_simp
  subst hz7
  grind

theorem rule88_fractional_real : rule88.HoldsF .real :=
  rubi534r80_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule94_fractional_real : CRule.HoldsF rule94 .real :=
  antiderivSubstHoldsF_sign (by decide) fun env H₀ => by
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hq : env "e" = env "c" ^ 2 * env "d" := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hd : 0 < env "d" := by simpa [CondF, evalF, DefinedF, Interp.real] using (H₀ _
      (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨-env "c" * (√(env "d") * |env "c"|)⁻¹, fun v => Real.arctan (env "c" * v)⁻¹, fun v hF =>
      ?_⟩
    dsimp only [rule94] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨hcv, k⟩, h₃, h₄⟩ := hF₀
    have hv : v ≠ 0 := right_ne_zero_of_mul hcv
    have hz : (env "c" * v)⁻¹ ≠ 0 := inv_ne_zero hcv
    have hv' := abs_pos.2 hv
    have hc' := abs_pos.2 hc
    have hR : 0 < 1 + ((env "c" * v)⁻¹) ^ 2 := by positivity
    have hr := Real.sqrt_pos.2 hR
    have hr₂ := Real.sq_sqrt hR.le
    have s := Real.sqrt_pos.2 hd
    have e : 1 + (env "c" ^ 2 * v ^ 2)⁻¹ = 1 + ((env "c" * v)⁻¹) ^ 2 := by
      rw [inv_pow, mul_pow]
    have eU : env "d" + env "e" * v ^ 2 = env "d" * ((env "c" * v) ^ 2 * (1 + ((env "c" * v)⁻¹) ^
      2)) := by
      rw [hq]
      field_simp
      ring
    have pU : 0 < env "d" + env "e" * v ^ 2 := by
      rw [eU]
      positivity
    have e₁ : √(env "d" + env "e" * v ^ 2) = √(env "d") * (|env "c"| * |v| * √(1 + ((env "c" * v)⁻¹)
      ^ 2)) := by
      rw [eU, Real.sqrt_mul hd.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul]
    have hD : HasStrictDerivAt (fun w => Real.arctan (env "c" * w)⁻¹)
        (-(env "c" * ((env "c" * v) ^ 2)⁻¹) * (1 + ((env "c" * v)⁻¹) ^ 2)⁻¹) v :=
      ((Real.hasStrictDerivAt_arctan _).comp v ((hasStrictDerivAt_inv hcv).comp v
        ((hasStrictDerivAt_id v).const_mul (env "c")))).congr_deriv (by
          simp only [Function.comp_apply, id]
          ring)
    have hD₀ : -(env "c" * ((env "c" * v) ^ 2)⁻¹) * (1 + ((env "c" * v)⁻¹) ^ 2)⁻¹ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hc (inv_ne_zero (pow_ne_zero 2 hcv))))
        (inv_ne_zero hR.ne')
    rw [Real.cos_arctan]
    refine ⟨hv, hcv, fun E hE hx => ?_, ⟨k, by positivity⟩, _, hD, hD₀, ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide) (by
      decide), e, e₁]
      refine ⟨⟨⟨mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hv), hR.le⟩, pU.le, by positivity⟩,
        ?_⟩
      generalize Real.arctan (env "c" * v)⁻¹ = A at *
      generalize √(1 + ((env "c" * v)⁻¹) ^ 2) = R at *
      generalize √(env "d") = S at *
      have a₁ := abs_mul_abs_self v
      have a₂ := abs_mul_abs_self (env "c")
      generalize |v| = a at *
      generalize |env "c"| = b at *
      field_simp
      linear_combination a₁
    · rw [e₁]
      generalize Real.arctan (env "c" * v)⁻¹ = A at *
      generalize √(1 + ((env "c" * v)⁻¹) ^ 2) = R at *
      generalize √(env "d") = S at *
      have a₁ := abs_mul_abs_self v
      have a₂ := abs_mul_abs_self (env "c")
      generalize |v| = a at *
      generalize |env "c"| = b at *
      rw [← hr₂]
      generalize (env "a" + env "b" * A) ^ env "p" = T
      field_simp
      linear_combination -T * a₁

end

end OSR.Rubi.S5_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S5_3_4.rule81_listRule73_fractional_real : OSR.Rubi.S5_3_4.rule81_listRule73.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_3_4.rule81_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_3_4.rule81_listRule73, OSR.Rubi.S5_3_4.rule81_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_4.rule81_nondegenerate_fractional_real

theorem OSR.Rubi.S5_3_4.rule81_listRule73_real : OSR.Rubi.S5_3_4.rule81_listRule73.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_4.rule81_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_3_4.rule81_listRule73, OSR.Rubi.S5_3_4.rule81_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule81_listRule73])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_4.rule81_nondegenerate_real

theorem OSR.Rubi.S5_3_4.rule82_fractional_real : OSR.Rubi.S5_3_4.rule82.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_3_4.rule82_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_3_4.rule82, OSR.Rubi.S5_3_4.rule82_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule82])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_4.rule82_nondegenerate_fractional_real

theorem OSR.Rubi.S5_3_4.rule82_real : OSR.Rubi.S5_3_4.rule82.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_4.rule82_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_3_4.rule82, OSR.Rubi.S5_3_4.rule82_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule82])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule82])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_4.rule82_nondegenerate_real

theorem OSR.Rubi.S5_3_4.rule89_listRule81_fractional_real : OSR.Rubi.S5_3_4.rule89_listRule81.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_3_4.rule89_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S5_3_4.rule89_listRule81, OSR.Rubi.S5_3_4.rule89_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S5_3_4.rule89_listRule81])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S5_3_4.rule89_listRule81])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule89_listRule81])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule89_listRule81])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_4.rule89_nondegenerate_fractional_real

theorem OSR.Rubi.S5_3_4.rule89_listRule81_real : OSR.Rubi.S5_3_4.rule89_listRule81.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_4.rule89_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S5_3_4.rule89_listRule81, OSR.Rubi.S5_3_4.rule89_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S5_3_4.rule89_listRule81])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S5_3_4.rule89_listRule81])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule89_listRule81])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule89_listRule81])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_4.rule89_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S5_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule101_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule101.conditions rule101.body rule101.result rule101.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule101, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, ⟨k3, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.arctan (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.arctan (c * x)) (e := (k1 : 𝕜)) (r := (a + I.arctan (c
      * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  have hz1 : x ^ (k3 - 2) = x ^ k3
      * (x ^ 2)⁻¹ := zpow_shift (n := k3) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := x) (e := (k3 : 𝕜) + -1 * 2) (r := x ^ k3
      * (x ^ 2)⁻¹) (k3 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + c ^ 2
      * d * x ^ 2) ((k2 : 𝕜) / 2) * (d + c ^ 2 * d * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨hp3.1, hp4.1⟩, H9, hp2.1⟩, ⟨hp3.1, H8⟩, H9, hp2.1⟩, ⟨H3, H3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) ((k2 : 𝕜) / 2) = X2 at *
  generalize x ^ k3 = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  field_simp
  ring

theorem rule101_fractional_real : rule101.HoldsF .real := rule101_linear Laws.real

theorem rule101_fractional_complex : rule101.HoldsF .complex := rule101_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule79_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals := by
  refine L.reduction (derivative% rule79) rfl (by decide) fun env hc x hF => ?_
  simp only [rule79, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨rfl, hq1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x) ((-1)
      * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H7)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨hp6.1, H9⟩, H10, hp2.1⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, H10, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.arctan ac H10 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H10)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule79_v2fractional_real : CRule.HoldsFX rule79.heads rule79 .real :=
  ⟨by simp [Supported, rule79.heads], fun E _ =>
    rule79_reduction (Laws.realWith E) (OrderLaws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule79_v2fractional_complex : CRule.HoldsFX rule79.heads rule79 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule79.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule79_reduction (Laws.offLog E) (OrderLaws.offLog E) (ArctanCalc.offLog E)

theorem rule79_listRule71_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule79_listRule71.conditions rule79_listRule71.body
        rule79_listRule71.result rule79_listRule71.integrals := by
  refine L.reduction (derivative% rule79_listRule71) rfl (by decide) fun env hc x hF => ?_
  simp only [rule79_listRule71, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨rfl, hq1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x) ((-1)
      * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H7)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨hp6.1, H9⟩, H10, hp2.1⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, H10, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.arctan ac H10 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H10)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule79_listRule71_v2fractional_real :
    CRule.HoldsFX rule79_listRule71.heads rule79_listRule71 .real :=
  ⟨by simp [Supported, rule79_listRule71.heads], fun E _ =>
    rule79_listRule71_reduction (Laws.realWith E) (OrderLaws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule79_listRule71_v2fractional_complex :
    CRule.HoldsFX rule79_listRule71.heads rule79_listRule71 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule79_listRule71.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule79_listRule71_reduction (Laws.offLog E) (OrderLaws.offLog E) (ArctanCalc.offLog E)

theorem rule80_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule80.conditions rule80.body rule80.result rule80.integrals := by
  refine L.reduction (derivative% rule80) rfl (by decide) fun env hc x hF => ?_
  simp only [rule80, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨rfl, hq1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x) ((-1)
      * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H7)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨hp6.1, H9⟩, ⟨H10, H11⟩, hp2.1⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, ⟨H10, H11⟩, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.arctan ac H11 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule80_v2fractional_real : CRule.HoldsFX rule80.heads rule80 .real :=
  ⟨by simp [Supported, rule80.heads], fun E _ =>
    rule80_reduction (Laws.realWith E) (OrderLaws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule80_v2fractional_complex : CRule.HoldsFX rule80.heads rule80 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule80.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule80_reduction (Laws.offLog E) (OrderLaws.offLog E) (ArctanCalc.offLog E)

theorem rule83_reduction [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule83.conditions rule83.body rule83.result rule83.integrals := by
  refine L.reduction (derivative% rule83) rfl (by decide) fun env hc x hF => ?_
  simp only [rule83, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H10) (by linear_combination h)
  have hn2 : d + c ^ 2 * d * x ^ 2 ≠ 0 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  have hn5 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn5)
  have hn7 : m + 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne H9 hn2)⟩, ⟨H8, H10⟩, H9, (L.root_ne H9 hn2)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn6⟩, hn6⟩, hn7⟩, fun _ => hn2, fun _ => FnDeriv.arctan ac H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hn2)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H10)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X2 at *
  generalize I.arctan (c * x) = X3 at *
  have hd_hs1 : (c ^ 2 * x ^ 2 + 1) ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : d = X2 ^ 2 / (c ^ 2
      * x ^ 2 + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (c ^ 2 * x ^ 2 + 1) + c ^ 2 * (X2 ^ 2 / (c ^ 2 * x ^ 2 + 1))
      * x ^ 2 = D1 at *
  generalize eD2 : 1 + (c * x) ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule83_v2fractional_real : CRule.HoldsFX rule83.heads rule83 .real :=
  ⟨by simp [Supported, rule83.heads], fun E _ =>
    rule83_reduction (Laws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule83_v2fractional_complex : CRule.HoldsFX rule83.heads rule83 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule83.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule83_reduction (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule83_listRule75_reduction [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule83_listRule75.conditions rule83_listRule75.body
        rule83_listRule75.result rule83_listRule75.integrals := by
  refine L.reduction (derivative% rule83_listRule75) rfl (by decide) fun env hc x hF => ?_
  simp only [rule83_listRule75, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H10) (by linear_combination h)
  have hn2 : d + c ^ 2 * d * x ^ 2 ≠ 0 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  have hn5 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn5)
  have hn7 : m + 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne H9 hn2)⟩, ⟨H8, H10⟩, H9, (L.root_ne H9 hn2)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn6⟩, hn6⟩, hn7⟩, fun _ => hn2, fun _ => FnDeriv.arctan ac H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hn2)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H10)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X2 at *
  generalize I.arctan (c * x) = X3 at *
  have hd_hs1 : (c ^ 2 * x ^ 2 + 1) ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : d = X2 ^ 2 / (c ^ 2
      * x ^ 2 + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (c ^ 2 * x ^ 2 + 1) + c ^ 2 * (X2 ^ 2 / (c ^ 2 * x ^ 2 + 1))
      * x ^ 2 = D1 at *
  generalize eD2 : 1 + (c * x) ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule83_listRule75_v2fractional_real :
    CRule.HoldsFX rule83_listRule75.heads rule83_listRule75 .real :=
  ⟨by simp [Supported, rule83_listRule75.heads], fun E _ =>
    rule83_listRule75_reduction (Laws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule83_listRule75_v2fractional_complex :
    CRule.HoldsFX rule83_listRule75.heads rule83_listRule75 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule83_listRule75.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule83_listRule75_reduction (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule84_reduction [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule84.conditions rule84.body rule84.result rule84.integrals := by
  refine L.reduction (derivative% rule84) rfl (by decide) fun env hc x hF => ?_
  simp only [rule84, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H11) (by
    rw [show 1 + (c * x)⁻¹ ^ 2 = (c ^ 2 * x ^ 2 + 1) * (1 / (c ^ 2 * x ^ 2)) by (field_simp), h,
        zero_mul])
  have hn3 : d + c ^ 2 * d * x ^ 2 ≠ 0 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  have hn6 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn6)
  have hn8 : m + 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne H9 hn3)⟩, ⟨H8, H10, H11⟩, H9, (L.root_ne H9 hn3)⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      H9⟩, H10, H11⟩, hn7⟩, hn7⟩, hn8⟩, fun _ => hn3, fun _ => FnDeriv.arctan ac H11 rfl⟩, ?_⟩
  have hx1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hn3)
  have hx2 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H11)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X2 at *
  generalize I.arctan (c * x)⁻¹ = X3 at *
  have hd_hs1 : (c ^ 2 * x ^ 2 + 1) ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : d = X2 ^ 2 / (c ^ 2
      * x ^ 2 + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (c ^ 2 * x ^ 2 + 1) + c ^ 2 * (X2 ^ 2 / (c ^ 2 * x ^ 2 + 1))
      * x ^ 2 = D1 at *
  generalize eD2 : 1 + (c * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule84_v2fractional_real : CRule.HoldsFX rule84.heads rule84 .real :=
  ⟨by simp [Supported, rule84.heads], fun E _ =>
    rule84_reduction (Laws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule84_v2fractional_complex : CRule.HoldsFX rule84.heads rule84 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule84.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule84_reduction (Laws.offLog E) (ArctanCalc.offLog E)

end

end OSR.Rubi.S5_3_4
