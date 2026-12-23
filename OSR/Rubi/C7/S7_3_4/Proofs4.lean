module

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
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_4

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
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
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
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule90,Defined,eval,Interp.real,hp,hp1,hm,hm1,hm2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.lp43HyperKernels_coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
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
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w := (hasDerivAt_id' t).const_mul (env "f")
    have wP := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t w
    have first := ((((wP.const_mul (-(env "f"))).mul rt).mul aP).mul_const (((env "c")^2*(env "d")*(env "m"))⁻¹))
    have ans := (first.add (s1.const_mul ((env "b")*(env "f")*(env "p")*((env "c")*(env "m"))⁻¹))).add (s2.const_mul ((env "f")^2*((env "m")-1)*((env "c")^2*(env "m"))⁻¹))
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
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p kp
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq
      rw [EE]
      field_simp [hc,ht,den,hr,hd,mNZ]
      ring_nf
      have hdNorm : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [hdNorm]
      ring_nf
      rw [sq]
      ring

theorem rule98_real : rule98.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule98.conditions rule98.body rule98.result rule98.integrals
  intro env gs t source
  have gE := gs _ (show rule98.conditions[0]! ∈ rule98.conditions by simp [rule98])
  norm_num [rule98,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  have gp := gs _ (show rule98.conditions[1]! ∈ rule98.conditions by simp [rule98])
  norm_num [rule98,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule98,Defined,eval,Interp.real,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule98.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule98,Defined,eval,Interp.real,hp,hp1] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.lp43HyperKernels_coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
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
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have iw := (hasDerivAt_id' t).inv ht
    have first := (((rt.neg.mul aP).mul iw).mul_const (env "d")⁻¹)
    have ans := first.add (s1.const_mul ((env "b")*(env "c")*(env "p")))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg] ; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←ep]
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p kp
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq
      rw [EE]
      field_simp [hc,ht,den,hr,hd]
      ring_nf
      have hdNorm : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [hdNorm]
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
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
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
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule78,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.lp43HyperKernels_coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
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
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have q1 := (hasDerivAt_zpow (q+1) ((env "d")+(env "e")*t^2) (Or.inl base)).comp t qSlope
    have w1 := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have w0 := (hasDerivAt_zpow m ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have aP1 := (hasDerivAt_zpow (p-1) ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have first := (((w0.const_mul (-(env "b")*(env "p"))).mul q1).mul aP1).mul_const ((env "c")*(env "d")*(env "m")^2)⁻¹
    have second := (((w1.const_mul ((env "f"))).mul q1).mul aP).mul_const ((env "c")^2*(env "d")*(env "m"))⁻¹
    have ans := ((first.add second).add (s1.const_mul ((env "b")^2*(env "p")*((env "p")-1)*((env "m")^2)⁻¹))).add (s2.const_mul (-(env "f")^2*((env "m")-1)*((env "c")^2*(env "d")*(env "m"))⁻¹))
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
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p (by omega)
      have a2 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (p-1) (by omega)
      simp only [sub_eq_add_neg] at a1 a2
      rw [show p + -2 = p + -1 + -1 by ring,a1,a2]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1 + -1) = R
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,NZ,hd]
      rw [EQ]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
      ring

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
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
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
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule100,Defined,eval,Interp.real,hm,hm1,hm2,hp,hp1] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.lp43HyperKernels_coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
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
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w1 := (hasDerivAt_zpow (m+1) ((env "f")*t) (Or.inl nzW)).comp t wSlope
    have first := ((w1.mul rt).mul aP).mul_const ((env "d")*(env "f")*((env "m")+1))⁻¹
    have ans := (first.add (s1.const_mul (-(env "b")*(env "c")*(env "p")*((env "f")*((env "m")+1))⁻¹))).add (s2.const_mul ((env "c")^2*((env "m")+2)*((env "f")^2*((env "m")+1))⁻¹))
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
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p (by omega)
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq ⊢
      field_simp [hc,ht,den,NZ,hd,hf,hr]
      ring_nf
      rw [sq]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_1_r101 with non-degeneracy conditions (numerically checked) -/
def rule89_listRule101Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r101_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:101"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "p")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0)]
  priority := 9932
  description := "RUBI 7.3.1 #101"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:101" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#101"

/-- integration.rubi_7_3_1_r94 with non-degeneracy conditions (numerically checked) -/
def rule82_listRule94Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r94_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15203
  description := "RUBI 7.3.1 #94"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:94" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#94"

/-- integration.rubi_7_3_4_r74 with non-degeneracy conditions (numerically checked) -/
def rule82_listRule74_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r74_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15222
  description := "RUBI 7.3.4 #74"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:74" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#74"

/-- integration.rubi_7_3_4_r81 with non-degeneracy conditions (numerically checked) -/
def rule89_listRule81_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r81_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "p")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0)]
  priority := 10130
  description := "RUBI 7.3.4 #81"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:81" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#81"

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

theorem rule97_listRule89_real : rule97_listRule89.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule97_listRule89.conditions rule97_listRule89.body rule97_listRule89.result rule97_listRule89.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have he : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rule97_listRule89])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule97_listRule89, Defined, eval, Interp.real, hk, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hk
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule97_listRule89])
    simp [Cond.Holds, Defined, eval, Interp.real, h_p] at h
    exact_mod_cast h
  have ep : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule97_listRule89.body →
      -1 < env "c" * w ∧ env "c" * w < 1 ∧ 0 < (env "d" + env "e" * w ^ 2) ∧ w ≠ 0 := by
    intro w h
    simp [rule97_listRule89, Defined, eval, Interp.real, hk, i2, im1, show ¬ k < 0 by omega] at h
    exact ⟨h.1.1, h.1.2, lt_of_le_of_ne h.2.1 (fun h0 => h.2.2.2 (by rw [← h0, Real.sqrt_zero])), h.2.2.1⟩
  obtain ⟨hd1, hd2, hQ, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule97_listRule89, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hs := Real.sqrt_ne_zero'.2 (hb.2.2.1)
    have hle := (hb.2.2.1).le
    simp [Defined, eval, Interp.real, hk, i2, im1, ep, ep', show ¬ k - 1 < 0 by omega]
    first | done | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.2.2.1).le
    simp [rule97_listRule89, Defined, eval, recEnv, Interp.real, hk, i2, im1, show ¬ k < 0 by omega, hd0]
    first | done | tauto | (trace_state; sorry)
  · simp only [rule97_listRule89, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (t * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ using 1; simp [eval, Interp.real, hk, i2, im1, ep, ep']
    have hfun : (fun w => eval Interp.real (recEnv env (rule97_listRule89.integrals.map (·.1)) Φ "x" w) rule97_listRule89.result) =
        fun w => -1 * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * w)⁻¹ + env "b" * env "c" * env "p" * Φ "I1" w := by
      funext w; simp [rule97_listRule89, eval, recEnv, Interp.real, hk, i2, im1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule97_listRule89.body = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (t ^ 2 * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule97_listRule89, eval, Interp.real, hk, i2, im1]
    rw [hfun, hEF]
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hdx := ((hasDerivAt_id t).const_mul (env "d")).inv (mul_ne_zero hd0 ht0)
    refine ((((hq.const_mul (-1)).mul hMk).mul hdx).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one]
    have hD1 : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith)
    have hD1' : (1 - env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 - env "c" ^ 2 * t ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring, h_p]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.artanh (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (-(env "c" ^ 2 * env "d")) * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 - (env "c" * t) ^ 2) := by
      rw [eq_div_iff hD1]; linear_combination -hq2
    rw [hd]
    field_simp
    ring

theorem rule97_listRule109Section7_3_1_real : rule97_listRule109Section7_3_1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule97_listRule109Section7_3_1.conditions rule97_listRule109Section7_3_1.body rule97_listRule109Section7_3_1.result rule97_listRule109Section7_3_1.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have he : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rule97_listRule109Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule97_listRule109Section7_3_1, Defined, eval, Interp.real, hk, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hk
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule97_listRule109Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, h_p] at h
    exact_mod_cast h
  have ep : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule97_listRule109Section7_3_1.body →
      -1 < env "c" * w ∧ env "c" * w < 1 ∧ 0 < (env "d" + env "e" * w ^ 2) ∧ w ≠ 0 := by
    intro w h
    simp [rule97_listRule109Section7_3_1, Defined, eval, Interp.real, hk, i2, im1, show ¬ k < 0 by omega] at h
    exact ⟨h.1.1, h.1.2, lt_of_le_of_ne h.2.1 (fun h0 => h.2.2.2 (by rw [← h0, Real.sqrt_zero])), h.2.2.1⟩
  obtain ⟨hd1, hd2, hQ, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule97_listRule109Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hs := Real.sqrt_ne_zero'.2 (hb.2.2.1)
    have hle := (hb.2.2.1).le
    simp [Defined, eval, Interp.real, hk, i2, im1, ep, ep', show ¬ k - 1 < 0 by omega]
    first | done | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.2.2.1).le
    simp [rule97_listRule109Section7_3_1, Defined, eval, recEnv, Interp.real, hk, i2, im1, show ¬ k < 0 by omega, hd0]
    first | done | tauto | (trace_state; sorry)
  · simp only [rule97_listRule109Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (t * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ using 1; simp [eval, Interp.real, hk, i2, im1, ep, ep']
    have hfun : (fun w => eval Interp.real (recEnv env (rule97_listRule109Section7_3_1.integrals.map (·.1)) Φ "x" w) rule97_listRule109Section7_3_1.result) =
        fun w => -1 * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * w)⁻¹ + env "b" * env "c" * env "p" * Φ "I1" w := by
      funext w; simp [rule97_listRule109Section7_3_1, eval, recEnv, Interp.real, hk, i2, im1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule97_listRule109Section7_3_1.body = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (t ^ 2 * Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule97_listRule109Section7_3_1, eval, Interp.real, hk, i2, im1]
    rw [hfun, hEF]
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hdx := ((hasDerivAt_id t).const_mul (env "d")).inv (mul_ne_zero hd0 ht0)
    refine ((((hq.const_mul (-1)).mul hMk).mul hdx).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one]
    have hD1 : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith)
    have hD1' : (1 - env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 - env "c" ^ 2 * t ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring, h_p]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.artanh (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (-(env "c" ^ 2 * env "d")) * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 - (env "c" * t) ^ 2) := by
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

theorem rule99_listRule91_real : rule99_listRule91.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule99_listRule91.conditions rule99_listRule91.body rule99_listRule91.result rule99_listRule91.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have he : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rule99_listRule91])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule99_listRule91, Defined, eval, Interp.real, hk, i2, im1] at h
  rcases hkm : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule99_listRule91, Defined, eval, Interp.real, hk, hkm, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hk
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hkm
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule99_listRule91])
    simp [Cond.Holds, Defined, eval, Interp.real, h_p] at h
    exact_mod_cast h
  have hkm0 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule99_listRule91])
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
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule99_listRule91.body →
      -1 < env "c" * w ∧ env "c" * w < 1 ∧ 0 < (env "d" + env "e" * w ^ 2) ∧ env "f" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rule99_listRule91, Defined, eval, Interp.real, hk, hkm, i2, im1, show ¬ k < 0 by omega, show km < 0 by omega] at h
    have hsq : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    have hle : 0 ≤ (env "d" + env "e" * w ^ 2) := by tauto
    have hlt : 0 < (env "d" + env "e" * w ^ 2) := lt_of_le_of_ne hle (fun h0 => hsq (by rw [← h0, Real.sqrt_zero]))
    first | tauto | (trace_state; sorry)
  obtain ⟨hd1, hd2, hQ, hf0, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule99_listRule91, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hs := Real.sqrt_ne_zero'.2 (hb.2.2.1)
      have hle := (hb.2.2.1).le
      simp [Defined, eval, Interp.real, hk, i2, im1, ep, ep', em1, em2, show ¬ k - 1 < 0 by omega, show ¬ k < 0 by omega]
      first | done | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.2.2.1).le
    simp [rule99_listRule91, Defined, eval, recEnv, Interp.real, hk, i2, im1, em1, show ¬ k < 0 by omega, hd0, hm1']
    first | done | tauto | (trace_state; sorry)
  · simp only [rule99_listRule91, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (km + 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ1 using 1; simp [eval, Interp.real, hk, i2, im1, ep, ep', em1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (km + 2) * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ2 using 1; simp [eval, Interp.real, hk, i2, im1, em2]
    have hfun : (fun w => eval Interp.real (recEnv env (rule99_listRule91.integrals.map (·.1)) Φ "x" w) rule99_listRule91.result) =
        fun w => (env "f" * w) ^ (km + 1) * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * env "f" * (env "m" + 1))⁻¹
          + -1 * env "b" * env "c" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w
          + 1 * env "c" ^ 2 * (env "m" + 2) * (env "f" ^ 2 * (env "m" + 1))⁻¹ * Φ "I2" w := by
      funext w; simp [rule99_listRule91, eval, recEnv, Interp.real, hk, i2, im1, em1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule99_listRule91.body = (env "f" * t) ^ km * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule99_listRule91, eval, Interp.real, hk, hkm, i2, im1]
    rw [hfun, hEF]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hfx : HasDerivAt (fun w => env "f" * w) (env "f") t := by
      simpa using (hasDerivAt_id t).const_mul (env "f")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hX := (hasDerivAt_zpow (km + 1) _ (Or.inl hft)).comp t hfx
    refine (((((hX.mul hq).mul hMk).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one, add_sub_cancel_right]
    have hD1 : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith)
    have hD1' : (1 - env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 - env "c" ^ 2 * t ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    have hD1'' : (1 - t ^ 2 * env "c" ^ 2) ≠ 0 := by rw [show (1 - t ^ 2 * env "c" ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring,
      zpow_add₀ hft km 2, zpow_add_one₀ hft km, h_p, h_m]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.artanh (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    generalize (env "f" * t) ^ km = X
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (-(env "c" ^ 2 * env "d")) * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 - (env "c" * t) ^ 2) := by
      rw [eq_div_iff hD1]; linear_combination -hq2
    rw [hd]
    push_cast
    have hm1x : 1 + (km : ℝ) ≠ 0 := by rw [add_comm]; exact hm1
    field_simp
    first | ring1 | (push_cast; ring1) | (simp only [Int.cast_add, Int.cast_one]; ring1) | (trace_state; sorry)

theorem rule99_listRule111Section7_3_1_real : rule99_listRule111Section7_3_1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule99_listRule111Section7_3_1.conditions rule99_listRule111Section7_3_1.body rule99_listRule111Section7_3_1.result rule99_listRule111Section7_3_1.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have he : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rule99_listRule111Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h
    linear_combination h
  rcases hk : intValue? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule99_listRule111Section7_3_1, Defined, eval, Interp.real, hk, i2, im1] at h
  rcases hkm : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule99_listRule111Section7_3_1, Defined, eval, Interp.real, hk, hkm, i2, im1] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hk
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hkm
  have hk0 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule99_listRule111Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, h_p] at h
    exact_mod_cast h
  have hkm0 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule99_listRule111Section7_3_1])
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
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule99_listRule111Section7_3_1.body →
      -1 < env "c" * w ∧ env "c" * w < 1 ∧ 0 < (env "d" + env "e" * w ^ 2) ∧ env "f" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rule99_listRule111Section7_3_1, Defined, eval, Interp.real, hk, hkm, i2, im1, show ¬ k < 0 by omega, show km < 0 by omega] at h
    have hsq : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    have hle : 0 ≤ (env "d" + env "e" * w ^ 2) := by tauto
    have hlt : 0 < (env "d" + env "e" * w ^ 2) := lt_of_le_of_ne hle (fun h0 => hsq (by rw [← h0, Real.sqrt_zero]))
    first | tauto | (trace_state; sorry)
  obtain ⟨hd1, hd2, hQ, hf0, ht0⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; rw [he, h0] at hQ; simp at hQ
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule99_listRule111Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hs := Real.sqrt_ne_zero'.2 (hb.2.2.1)
      have hle := (hb.2.2.1).le
      simp [Defined, eval, Interp.real, hk, i2, im1, ep, ep', em1, em2, show ¬ k - 1 < 0 by omega, show ¬ k < 0 by omega]
      first | done | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hle := (hb.2.2.1).le
    simp [rule99_listRule111Section7_3_1, Defined, eval, recEnv, Interp.real, hk, i2, im1, em1, show ¬ k < 0 by omega, hd0, hm1']
    first | done | tauto | (trace_state; sorry)
  · simp only [rule99_listRule111Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (km + 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ1 using 1; simp [eval, Interp.real, hk, i2, im1, ep, ep', em1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (km + 2) * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ2 using 1; simp [eval, Interp.real, hk, i2, im1, em2]
    have hfun : (fun w => eval Interp.real (recEnv env (rule99_listRule111Section7_3_1.integrals.map (·.1)) Φ "x" w) rule99_listRule111Section7_3_1.result) =
        fun w => (env "f" * w) ^ (km + 1) * Real.sqrt (env "d" + env "e" * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * env "f" * (env "m" + 1))⁻¹
          + -1 * env "b" * env "c" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w
          + 1 * env "c" ^ 2 * (env "m" + 2) * (env "f" ^ 2 * (env "m" + 1))⁻¹ * Φ "I2" w := by
      funext w; simp [rule99_listRule111Section7_3_1, eval, recEnv, Interp.real, hk, i2, im1, em1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule99_listRule111Section7_3_1.body = (env "f" * t) ^ km * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule99_listRule111Section7_3_1, eval, Interp.real, hk, hkm, i2, im1]
    rw [hfun, hEF]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
    have hq := hQd.sqrt hQ.ne'
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hfx : HasDerivAt (fun w => env "f" * w) (env "f") t := by
      simpa using (hasDerivAt_id t).const_mul (env "f")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hMk := (hasDerivAt_zpow k _ (Or.inr hk0.le)).comp t hM
    have hX := (hasDerivAt_zpow (km + 1) _ (Or.inl hft)).comp t hfx
    refine (((((hX.mul hq).mul hMk).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, id, mul_one, add_sub_cancel_right]
    have hD1 : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith)
    have hD1' : (1 - env "c" ^ 2 * t ^ 2) ≠ 0 := by rw [show (1 - env "c" ^ 2 * t ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    have hD1'' : (1 - t ^ 2 * env "c" ^ 2) ≠ 0 := by rw [show (1 - t ^ 2 * env "c" ^ 2) = (1 - (env "c" * t) ^ 2) by ring]; exact hD1
    rw [show (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) * (env "a" + env "b" * Real.artanh (env "c" * t)) by
      rw [← Toolkit.real_zpow_succ_of_nonneg _ _ (by omega)]; congr 1; ring,
      zpow_add₀ hft km 2, zpow_add_one₀ hft km, h_p, h_m]
    have hq2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = (env "d" + env "e" * t ^ 2) := Real.sq_sqrt hQ.le
    have hq0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hQ
    generalize Real.artanh (env "c" * t) = AT
    generalize (env "a" + env "b" * AT) ^ (k - 1) = Mk
    generalize (env "f" * t) ^ km = X
    rw [he] at hq2 ⊢
    generalize Real.sqrt (env "d" + (-(env "c" ^ 2 * env "d")) * t ^ 2) = q at hq2 hq0 ⊢
    have hd : env "d" = q ^ 2 / (1 - (env "c" * t) ^ 2) := by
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

theorem rule82_listRule94Section7_3_1_nondegenerate_real : rule82_listRule94Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule82_listRule94Section7_3_1_nondegenerate.conditions rule82_listRule94Section7_3_1_nondegenerate.body
    rule82_listRule94Section7_3_1_nondegenerate.result rule82_listRule94Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m")
      (.int 1))) (.int 0)) (by simp [rule82_listRule94Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule82_listRule94Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hmq : env "m" + 2 * env "q" + 3 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))
      (.int 0)) (by simp [rule82_listRule94Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule82_listRule94Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hd, hf⟩, hm1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule82_listRule94Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule82_listRule94Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule82_listRule94Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have hp : env "p" = (l : ℝ) := (intValue?_eq _ _).1 hkp
  have hl : 0 < l := by rw [hp] at hpos; exact_mod_cast hpos
  have hl0 : ¬ l < 0 := by omega
  have hl1 : ¬ l - 1 < 0 := by omega
  have hl1' : ¬ l < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (l - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep' : intValue? (env "p" - 1) = some (l - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule82_listRule94Section7_3_1_nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ^ 2 ≠ 0) ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule82_listRule94Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hl0] at h
    tauto
  obtain ⟨hk0, ⟨hcz, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have hft : env "f" * t ≠ 0 := mul_ne_zero hf ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule82_listRule94Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, Interp.real, em1, hkq, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hl1, hf, hB.2.1.1,
      hB.2.1.2, hB.2.2.1, hB.2.2.2]
    exact hB.1
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule82_listRule94Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, em1, eq1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hd,
      hf, hm1, hl0, hB.2.1.1, hB.2.1.2, hB.2.2.1, hB.2.2.2]
    intro h
    exact hB.1 (by omega)
  · simp only [rule82_listRule94Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j + 1) * (env "d" + env "e" * t ^ 2) ^ k *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l - 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, hkq, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule82_listRule94Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule82_listRule94Section7_3_1_nondegenerate.result) =
        fun w => (env "f" * w) ^ (j + 1) * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ l *
            (env "d" * env "f" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule82_listRule94Section7_3_1_nondegenerate, eval, recEnv, Interp.real, em1, eq1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule82_listRule94Section7_3_1_nondegenerate.body =
        (env "f" * t) ^ j * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l := by
      simp [rule82_listRule94Section7_3_1_nondegenerate, eval, Interp.real, hkm, hkq, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hA := ((S7_3.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hFj := (hasDerivAt_zpow (j + 1) _ (Or.inl hft)).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hQ := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hP := (hasDerivAt_zpow l _ (Or.inr hl.le)).comp t hA
    refine ((((hFj.mul hQ).mul hP).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, add_sub_cancel_right]
    rw [zpow_add_one₀ hft, Toolkit.real_zpow_succ_of _ _ hz0]
    have hAl : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) (l - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAl]
    have hj1r : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hk1r : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    have hlr : ((l : ℤ) : ℝ) = env "p" := hp.symm
    rw [hj1r, hk1r, hlr]
    have hD := S7_3.one_sub_sq_inv_ne hct h1 h2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    have hmv : env "m" = -2 * env "q" - 3 := by linear_combination hmq
    generalize (env "f" * t) ^ j = P
    generalize (env "d" + env "e" * t ^ 2) ^ k = Q
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l - 1) = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ = T
    rw [hdenD, he']
    field_simp
    rw [hmv]
    ring

theorem rule82_listRule74_nondegenerate_real : rule82_listRule74_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule82_listRule74_nondegenerate.conditions rule82_listRule74_nondegenerate.body
    rule82_listRule74_nondegenerate.result rule82_listRule74_nondegenerate.integrals
  exact rule82_listRule94Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule89_listRule101Section7_3_1_nondegenerate_real : rule89_listRule101Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule89_listRule101Section7_3_1_nondegenerate.conditions rule89_listRule101Section7_3_1_nondegenerate.body
    rule89_listRule101Section7_3_1_nondegenerate.result rule89_listRule101Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "c" ^ 2 * env "d" * env "m" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m"))
      (.int 0)) (by simp [rule89_listRule101Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule89_listRule101Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule89_listRule101Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hmgt : 1 < env "m" := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rule89_listRule101Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    at hW'
  obtain ⟨⟨hcz, hd⟩, hm0⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule89_listRule101Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule89_listRule101Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hj : 2 ≤ j := by
    have : (1 : ℝ) < j := hm ▸ hmgt
    exact_mod_cast (show (1 : ℤ) < j by exact_mod_cast this)
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hp ▸ hpos
    exact_mod_cast this
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hj2 : ¬ j - 2 < 0 := by omega
  have hj2' : ¬ j < 2 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em2 : intValue? (env "m" + -2) = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule89_listRule101Section7_3_1_nondegenerate.body →
      0 < env "d" + env "e" * w ^ 2 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule89_listRule101Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj0, hk0] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨?_, h1, h2⟩
    have hs : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule89_listRule101Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj1, hk1, hB.1.le,
        hB.1.ne', hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, Interp.real, em2, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj2, hk0, hB.1.le,
        hB.1.ne', hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule89_listRule101Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz, hd,
      hm0, hj1, hk0, hB.1.le, hB.2.1, hB.2.2]
  · simp only [rule89_listRule101Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 2) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
        (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, em2, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule89_listRule101Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule89_listRule101Section7_3_1_nondegenerate.result) =
        fun w => -env "f" * (env "f" * w) ^ (j - 1) * Real.sqrt (env "d" + env "e" * w ^ 2) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k *
            (env "c" ^ 2 * env "d" * env "m")⁻¹ +
          env "b" * env "f" * env "p" * (env "c" * env "m")⁻¹ * Φ "I1" w +
          env "f" ^ 2 * (env "m" - 1) * (env "c" ^ 2 * env "m")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule89_listRule101Section7_3_1_nondegenerate, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval Interp.real (Function.update env "x" t) rule89_listRule101Section7_3_1_nondegenerate.body =
        (env "f" * t) ^ j * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule89_listRule101Section7_3_1_nondegenerate, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hF1 := (hasDerivAt_zpow (j - 1) _ (Or.inr (by omega))).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hS := (Real.hasDerivAt_sqrt hD0.ne').comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hP := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((((hF1.const_mul (-env "f")).mul hS).mul hP).mul_const _).add
      (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    have h2 : (env "f" * t) ^ j = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 2 := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 2 (by omega)
      rwa [show j - 2 + ((2 : ℕ) : ℤ) = j by push_cast; ring] at this
    have h1 : (env "f" * t) ^ (j - 1) = (env "f" * t) ^ (j - 2) * (env "f" * t) := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 1 (by omega)
      rwa [show j - 2 + ((1 : ℕ) : ℤ) = j - 1 by push_cast; ring, pow_one] at this
    have h0 : (env "f" * t) ^ (j - 1 - 1) = (env "f" * t) ^ (j - 2) := by
      rw [show j - 1 - 1 = j - 2 by ring]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (k - 1) 1
        (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [h0, h2, h1, hAk]
    have hjr : ((j - 1 : ℤ) : ℝ) = env "m" - 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hD := S7_3.one_sub_sq_mul_ne hc1 hc2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hS2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = env "d" + env "e" * t ^ 2 :=
      Real.sq_sqrt hD0.le
    have hS0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hD0).ne'
    generalize (env "f" * t) ^ (j - 2) = P at *
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = R at *
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T at *
    generalize Real.sqrt (env "d" + env "e" * t ^ 2) = S at *
    rw [he'] at hS2 ⊢
    field_simp
    linear_combination (-P * R * env "f" ^ 2 * (-T * env "c" ^ 2 * env "m" * t ^ 2 +
      T * env "c" ^ 2 * t ^ 2 + T * env "m" - T + env "b" * env "c" * env "p" * t)) * hS2

theorem rule89_listRule81_nondegenerate_real : rule89_listRule81_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule89_listRule81_nondegenerate.conditions rule89_listRule81_nondegenerate.body
    rule89_listRule81_nondegenerate.result rule89_listRule81_nondegenerate.integrals
  exact rule89_listRule101Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #109: lowering `p` by 1. -/
theorem rubi731r109_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule97_listRule109Section7_3_1.conditions
      rule97_listRule109Section7_3_1.body rule97_listRule109Section7_3_1.result
      rule97_listRule109Section7_3_1.integrals := by
  intro env hcs t hF
  simp [rule97_listRule109Section7_3_1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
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
  refine (((((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v))
    hbb.self_of_nhds (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbai hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arctanh (c * t) = z2 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z2 = z2 at *
  have hbda_t : t ≠ 0 := by
    rintro rfl
    simp at hbda0
  field_simp
  subst hz2
  grind

theorem rule97_listRule109Section7_3_1_fractional_real : rule97_listRule109Section7_3_1.HoldsF .real :=
  rubi731r109_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule97_listRule109Section7_3_1_fractional_complex : rule97_listRule109Section7_3_1.HoldsF .complex :=
  rubi731r109_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #111: splitting into two integrals. -/
theorem rubi731r111_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule99_listRule111Section7_3_1.conditions
      rule99_listRule111Section7_3_1.body rule99_listRule111Section7_3_1.result
      rule99_listRule111Section7_3_1.integrals := by
  intro env hcs t hF
  simp [rule99_listRule111Section7_3_1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hl1, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbd.self_of_nhds hbeu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v))
    hbc.self_of_nhds (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn Op1.arctanh (c * t) = z2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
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

theorem rule99_listRule111Section7_3_1_fractional_real : rule99_listRule111Section7_3_1.HoldsF .real :=
  rubi731r111_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule99_listRule111Section7_3_1_fractional_complex : rule99_listRule111Section7_3_1.HoldsF .complex :=
  rubi731r111_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.1 #94: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi731r94Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule82_listRule94Section7_3_1_nondegenerate.conditions
      rule82_listRule94Section7_3_1_nondegenerate.body rule82_listRule94Section7_3_1_nondegenerate.result
      rule82_listRule94Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule82_listRule94Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, he2, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbe.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + 1) = W5 at *
  generalize P.pow (f * t) m = W6 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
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

theorem rule82_listRule94Section7_3_1_nondegenerate_fractional_real : rule82_listRule94Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r94Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule82_listRule94Section7_3_1_nondegenerate_fractional_complex : rule82_listRule94Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r94Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #101: splitting into two integrals. -/
theorem rubi731r101Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule89_listRule101Section7_3_1_nondegenerate.conditions
      rule89_listRule101Section7_3_1_nondegenerate.body rule89_listRule101Section7_3_1_nondegenerate.result
      rule89_listRule101Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule89_listRule101Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp' (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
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
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn Op1.arctanh (c * t) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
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

theorem rule89_listRule101Section7_3_1_nondegenerate_fractional_real : rule89_listRule101Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r101Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule89_listRule101Section7_3_1_nondegenerate_fractional_complex : rule89_listRule101Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r101Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule85_fractional_real : rule85.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule85_fractional_complex : rule85.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule86_fractional_real : rule86.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule86_fractional_complex : rule86.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S7_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1, OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1, OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_real : OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1, OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1, OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1, OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_real : OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1, OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule82_listRule74_fractional_complex : OSR.Rubi.S7_3_4.rule82_listRule74.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule82_listRule74, OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule82_listRule74_fractional_real : OSR.Rubi.S7_3_4.rule82_listRule74.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule82_listRule74, OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule82_listRule74_real : OSR.Rubi.S7_3_4.rule82_listRule74.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule82_listRule74, OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule82_listRule74])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule82_listRule94Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule89_listRule81_fractional_complex : OSR.Rubi.S7_3_4.rule89_listRule81.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule89_listRule81, OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule89_listRule81_fractional_real : OSR.Rubi.S7_3_4.rule89_listRule81.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule89_listRule81, OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule89_listRule81_real : OSR.Rubi.S7_3_4.rule89_listRule81.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule89_listRule81, OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule89_listRule81])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule89_listRule101Section7_3_1_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule87_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule87.conditions rule87.body rule87.result rule87.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule87, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1
      * 1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d))
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * (f * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨⟨H7, hp2.1⟩, H9, hp1.1⟩, ⟨hp3.1, hp2.1⟩, H9, hp1.1⟩, pow_ne_zero _ (H1), ?_⟩
  have hx1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule87_fractional_real : rule87.HoldsF .real := rule87_linear Laws.real

theorem rule87_fractional_complex : rule87.HoldsF .complex := rule87_linear Laws.complex

theorem rule88_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule88.conditions rule88.body rule88.result rule88.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule88, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hn1 : a + I.fn .arctanh (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, ])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1
      * 1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d))
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * (f * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨⟨H7, hp2.1⟩, ⟨H9, H10⟩, hp1.1⟩, ⟨hp3.1, hp2.1⟩, ⟨H9, H10⟩, hp1.1⟩, pow_ne_zero _ (H1),
      ?_⟩
  have hx1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule88_fractional_real : rule88.HoldsF .real := rule88_linear Laws.real

theorem rule88_fractional_complex : rule88.HoldsF .complex := rule88_linear Laws.complex

theorem rule101_listRule113Section7_3_1_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule101_listRule113Section7_3_1.conditions rule101_listRule113Section7_3_1.body rule101_listRule113Section7_3_1.result rule101_listRule113Section7_3_1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule101_listRule113Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, ⟨k3, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  have hz1 : x ^ (k3 - 2) = x ^ k3
      * (x ^ 2)⁻¹ := zpow_shift (n := k3) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := x) (e := (k3 : 𝕜) + -1 * 2) (r := x ^ k3
      * (x ^ 2)⁻¹) (k3 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) ((k2 : 𝕜) / 2)
      * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : -(c ^ 2 * d) ≠ 0 := by
    rw [show -(c ^ 2 * d) = (-1) * d * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (pow_ne_zero _ H5)
  refine ⟨⟨⟨⟨hp3.1, hp4.1⟩, H9, hp2.1⟩, ⟨hp3.1, H8⟩, H9, hp2.1⟩, ⟨hn2, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) ((k2 : 𝕜) / 2) = X2 at *
  generalize x ^ k3 = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  field_simp
  ring

theorem rule101_listRule113Section7_3_1_fractional_real : rule101_listRule113Section7_3_1.HoldsF .real := rule101_listRule113Section7_3_1_linear Laws.real

theorem rule101_listRule113Section7_3_1_fractional_complex : rule101_listRule113Section7_3_1.HoldsF .complex := rule101_listRule113Section7_3_1_linear Laws.complex

theorem rule101_listRule93_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule101_listRule93.conditions rule101_listRule93.body rule101_listRule93.result rule101_listRule93.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule101_listRule93, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, ⟨k3, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  have hz1 : x ^ (k3 - 2) = x ^ k3
      * (x ^ 2)⁻¹ := zpow_shift (n := k3) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := x) (e := (k3 : 𝕜) + -1 * 2) (r := x ^ k3
      * (x ^ 2)⁻¹) (k3 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) ((k2 : 𝕜) / 2)
      * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : -(c ^ 2 * d) ≠ 0 := by
    rw [show -(c ^ 2 * d) = (-1) * d * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (pow_ne_zero _ H5)
  refine ⟨⟨⟨⟨hp3.1, hp4.1⟩, H9, hp2.1⟩, ⟨hp3.1, H8⟩, H9, hp2.1⟩, ⟨hn2, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) ((k2 : 𝕜) / 2) = X2 at *
  generalize x ^ k3 = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  field_simp
  ring

theorem rule101_listRule93_fractional_real : rule101_listRule93.HoldsF .real := rule101_listRule93_linear Laws.real

theorem rule101_listRule93_fractional_complex : rule101_listRule93.HoldsF .complex := rule101_listRule93_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule79_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals := by
  refine L.reduction (derivative% rule79) rfl (by decide) fun env hc x hF => ?_
  simp only [rule79, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H11 rfl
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
      fun _ => FnDeriv.arctanh ic H10 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule79_fractional_real : rule79.HoldsF .real := rule79_reduction Laws.real .real .real

theorem rule79_fractional_complex : rule79.HoldsF .complex :=
    rule79_reduction Laws.complex .complex .complex

theorem rule79_listRule91Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule79_listRule91Section7_3_1.conditions
        rule79_listRule91Section7_3_1.body rule79_listRule91Section7_3_1.result
        rule79_listRule91Section7_3_1.integrals := by
  refine L.reduction (derivative% rule79_listRule91Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule79_listRule91Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H11 rfl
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
      fun _ => FnDeriv.arctanh ic H10 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule79_listRule91Section7_3_1_fractional_real : rule79_listRule91Section7_3_1.HoldsF .real
    := rule79_listRule91Section7_3_1_reduction Laws.real .real .real

theorem rule79_listRule91Section7_3_1_fractional_complex : rule79_listRule91Section7_3_1.HoldsF
    .complex := rule79_listRule91Section7_3_1_reduction Laws.complex .complex .complex

theorem rule79_listRule71_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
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
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H11 rfl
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
      fun _ => FnDeriv.arctanh ic H10 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule79_listRule71_fractional_real : rule79_listRule71.HoldsF .real :=
    rule79_listRule71_reduction Laws.real .real .real

theorem rule79_listRule71_fractional_complex : rule79_listRule71.HoldsF .complex :=
    rule79_listRule71_reduction Laws.complex .complex .complex

theorem rule80_listRule92Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule80_listRule92Section7_3_1.conditions
        rule80_listRule92Section7_3_1.body rule80_listRule92Section7_3_1.result
        rule80_listRule92Section7_3_1.integrals := by
  refine L.reduction (derivative% rule80_listRule92Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule80_listRule92Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p) 1 0 H12 rfl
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
      fun _ => FnDeriv.arctanh ic H11 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn5) (hn6)) (mul_ne_zero (pow_ne_zero _ H7) (pow_ne_zero _ hn4))
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + -(c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule80_listRule92Section7_3_1_fractional_real : rule80_listRule92Section7_3_1.HoldsF .real
    := rule80_listRule92Section7_3_1_reduction Laws.real .real .real

theorem rule80_listRule92Section7_3_1_fractional_complex : rule80_listRule92Section7_3_1.HoldsF
    .complex := rule80_listRule92Section7_3_1_reduction Laws.complex .complex .complex

theorem rule80_listRule72_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule80_listRule72.conditions rule80_listRule72.body
        rule80_listRule72.result rule80_listRule72.integrals := by
  refine L.reduction (derivative% rule80_listRule72) rfl (by decide) fun env hc x hF => ?_
  simp only [rule80_listRule72, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p) 1 0 H12 rfl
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
      fun _ => FnDeriv.arctanh ic H11 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn5) (hn6)) (mul_ne_zero (pow_ne_zero _ H7) (pow_ne_zero _ hn4))
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + -(c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule80_listRule72_fractional_real : rule80_listRule72.HoldsF .real :=
    rule80_listRule72_reduction Laws.real .real .real

theorem rule80_listRule72_fractional_complex : rule80_listRule72.HoldsF .complex :=
    rule80_listRule72_reduction Laws.complex .complex .complex

theorem rule83_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule83.conditions rule83.body rule83.result rule83.integrals := by
  refine L.reduction (derivative% rule83) rfl (by decide) fun env hc x hF => ?_
  simp only [rule83, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) - 1) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) + 1) * h)
  have hn3 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn2)
  have hn6 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn6)
  have hn8 : m + 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne H9 hn3)⟩, ⟨H8, H10⟩, H9, (L.root_ne H9 hn3)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn7⟩, hn7⟩, hn8⟩, fun _ => hn3, fun _ => FnDeriv.arctanh ic H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hn3)
  have hn9 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (c * x) = X3 at *
  have hn10 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn10
  obtain rfl : d = X2 ^ 2 / (-(c ^ 2
      * x ^ 2) + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X2 ^ 2 / (-(c ^ 2
      * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(c * x) ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule83_fractional_real : rule83.HoldsF .real := rule83_reduction Laws.real .real

theorem rule83_fractional_complex : rule83.HoldsF .complex := rule83_reduction Laws.complex .complex

theorem rule83_listRule95Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule83_listRule95Section7_3_1.conditions
        rule83_listRule95Section7_3_1.body rule83_listRule95Section7_3_1.result
        rule83_listRule95Section7_3_1.integrals := by
  refine L.reduction (derivative% rule83_listRule95Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule83_listRule95Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) - 1) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) + 1) * h)
  have hn3 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn2)
  have hn6 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn6)
  have hn8 : m + 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne H9 hn3)⟩, ⟨H8, H10⟩, H9, (L.root_ne H9 hn3)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn7⟩, hn7⟩, hn8⟩, fun _ => hn3, fun _ => FnDeriv.arctanh ic H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hn3)
  have hn9 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (c * x) = X3 at *
  have hn10 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn10
  obtain rfl : d = X2 ^ 2 / (-(c ^ 2
      * x ^ 2) + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X2 ^ 2 / (-(c ^ 2
      * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(c * x) ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule83_listRule95Section7_3_1_fractional_real : rule83_listRule95Section7_3_1.HoldsF .real
    := rule83_listRule95Section7_3_1_reduction Laws.real .real

theorem rule83_listRule95Section7_3_1_fractional_complex : rule83_listRule95Section7_3_1.HoldsF
    .complex := rule83_listRule95Section7_3_1_reduction Laws.complex .complex

theorem rule83_listRule75_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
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
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) - 1) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(c * x) + 1) * h)
  have hn3 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn2)
  have hn6 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn6)
  have hn8 : m + 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne H9 hn3)⟩, ⟨H8, H10⟩, H9, (L.root_ne H9 hn3)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn7⟩, hn7⟩, hn8⟩, fun _ => hn3, fun _ => FnDeriv.arctanh ic H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hn3)
  have hn9 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (c * x) = X3 at *
  have hn10 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn10
  obtain rfl : d = X2 ^ 2 / (-(c ^ 2
      * x ^ 2) + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X2 ^ 2 / (-(c ^ 2
      * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(c * x) ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule83_listRule75_fractional_real : rule83_listRule75.HoldsF .real :=
    rule83_listRule75_reduction Laws.real .real

theorem rule83_listRule75_fractional_complex : rule83_listRule75.HoldsF .complex :=
    rule83_listRule75_reduction Laws.complex .complex

theorem rule84_listRule96Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule84_listRule96Section7_3_1.conditions
        rule84_listRule96Section7_3_1.body rule84_listRule96Section7_3_1.result
        rule84_listRule96Section7_3_1.integrals := by
  refine L.reduction (derivative% rule84_listRule96Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule84_listRule96Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn1 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn3 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn4 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn3)
  have hn7 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn8 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn7)
  have hn9 : m + 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne H9 hn4)⟩, ⟨H8, H10, H11⟩, H9, (L.root_ne H9 hn4)⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      H9⟩, H10, H11⟩, hn8⟩, hn8⟩, hn9⟩, fun _ => hn4, fun _ => FnDeriv.arctanh ic H11 rfl⟩, ?_⟩
  have hs1 := L.root_sq _ H9
  refine eq_of_relation ((-(P.pow (f * x) m * (-a - I.fn .arctanh (c * x)⁻¹ * b + b * c
      * x))) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * (m + 2) * (c * x - 1) * (c * x + 1))) hs1 ?_
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hn4)
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn3)) (mul_ne_zero (pow_ne_zero _ H7) (pow_ne_zero _ hn2))
  have hn11 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn12 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X3 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  generalize eD4 : c * x - 1 = D4 at *
  generalize eD5 : c * x + 1 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule84_listRule96Section7_3_1_fractional_real : rule84_listRule96Section7_3_1.HoldsF .real
    := rule84_listRule96Section7_3_1_reduction Laws.real .real

theorem rule84_listRule96Section7_3_1_fractional_complex : rule84_listRule96Section7_3_1.HoldsF
    .complex := rule84_listRule96Section7_3_1_reduction Laws.complex .complex

theorem rule84_listRule76_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule84_listRule76.conditions rule84_listRule76.body
        rule84_listRule76.result rule84_listRule76.integrals := by
  refine L.reduction (derivative% rule84_listRule76) rfl (by decide) fun env hc x hF => ?_
  simp only [rule84_listRule76, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn1 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn3 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn4 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn3)
  have hn7 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn8 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn7)
  have hn9 : m + 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne H9 hn4)⟩, ⟨H8, H10, H11⟩, H9, (L.root_ne H9 hn4)⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      H9⟩, H10, H11⟩, hn8⟩, hn8⟩, hn9⟩, fun _ => hn4, fun _ => FnDeriv.arctanh ic H11 rfl⟩, ?_⟩
  have hs1 := L.root_sq _ H9
  refine eq_of_relation ((-(P.pow (f * x) m * (-a - I.fn .arctanh (c * x)⁻¹ * b + b * c
      * x))) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * (m + 2) * (c * x - 1) * (c * x + 1))) hs1 ?_
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hn4)
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn3)) (mul_ne_zero (pow_ne_zero _ H7) (pow_ne_zero _ hn2))
  have hn11 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn12 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X3 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  generalize eD4 : c * x - 1 = D4 at *
  generalize eD5 : c * x + 1 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule84_listRule76_fractional_real : rule84_listRule76.HoldsF .real :=
    rule84_listRule76_reduction Laws.real .real

theorem rule84_listRule76_fractional_complex : rule84_listRule76.HoldsF .complex :=
    rule84_listRule76_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The rule with the factor `1/f`, which Rubi's rule lacks. -/
def rule81_listRule93Section7_3_1_corrected : CRule := {rule81_listRule93Section7_3_1 with
  id := rule81_listRule93Section7_3_1.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f")
      (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add
      (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))
      (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m")
      (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int
      (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m")
      (.int 1))) (.int (-1)))) (.var "I1")))}

theorem rule81_listRule93Section7_3_1_corrected_reduction [CharZero 𝕜] (L : Laws I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule81_listRule93Section7_3_1_corrected.conditions
        rule81_listRule93Section7_3_1_corrected.body rule81_listRule93Section7_3_1_corrected.result
        rule81_listRule93Section7_3_1_corrected.integrals := by
  refine L.reduction (derivative% rule81_listRule93Section7_3_1_corrected) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule81_listRule93Section7_3_1_corrected, rule81_listRule93Section7_3_1, Conds, CondVal,
    Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * q - 3 := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := f * x) (e := ((-1) * 2 * q - 3) + 1) (r := P.pow (f * x) ((-1) * 2
      * q - 3) * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * q - 3) + 1 + -1) (r := P.pow (f * x) ((-1)
      * 2 * q - 3)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -2 * h)
  have hn2 : d * f * (((-1) * 2 * q - 3) + 1) ≠ 0 := by
    rw [show d * f * (((-1) * 2 * q - 3) + 1) = (-2) * d * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2)) (hn1)
  have hn3 : f * (((-1) * 2 * q - 3) + 1) ≠ 0 := by
    rw [show f * (((-1) * 2 * q - 3) + 1) = (-2) * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  refine ⟨⟨⟨hp1.1, H10⟩, H11, hp6.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H11, H12⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.arctanh ic H11 rfl⟩, ?_⟩
  have hx1 : a + b * I.fn .arctanh (c * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : ((-1) * 2 * q - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * q - 3) + 1 = (-2) * (q + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * q - 3) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(c * x) ^ 2 = D2 at *
  generalize eD3 : ((-1) * 2 * q - 3) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule81_listRule93Section7_3_1_corrected_fractional_real :
    rule81_listRule93Section7_3_1_corrected.HoldsF .real :=
    rule81_listRule93Section7_3_1_corrected_reduction Laws.real .real

theorem rule81_listRule93Section7_3_1_corrected_fractional_complex :
    rule81_listRule93Section7_3_1_corrected.HoldsF .complex :=
    rule81_listRule93Section7_3_1_corrected_reduction Laws.complex .complex

/-- The rule with the factor `1/f`, which Rubi's rule lacks. -/
def rule81_listRule73_corrected : CRule := {rule81_listRule73 with
  id := rule81_listRule73.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f")
      (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add
      (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))
      (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m")
      (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int
      (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m")
      (.int 1))) (.int (-1)))) (.var "I1")))}

theorem rule81_listRule73_corrected_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule81_listRule73_corrected.conditions
        rule81_listRule73_corrected.body rule81_listRule73_corrected.result
        rule81_listRule73_corrected.integrals := by
  refine L.reduction (derivative% rule81_listRule73_corrected) rfl (by decide) fun env hc x hF => ?_
  simp only [rule81_listRule73_corrected, rule81_listRule73, Conds, CondVal, Doms, Dom, val,
    withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * q - 3 := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := f * x) (e := ((-1) * 2 * q - 3) + 1) (r := P.pow (f * x) ((-1) * 2
      * q - 3) * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * q - 3) + 1 + -1) (r := P.pow (f * x) ((-1)
      * 2 * q - 3)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -2 * h)
  have hn2 : d * f * (((-1) * 2 * q - 3) + 1) ≠ 0 := by
    rw [show d * f * (((-1) * 2 * q - 3) + 1) = (-2) * d * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2)) (hn1)
  have hn3 : f * (((-1) * 2 * q - 3) + 1) ≠ 0 := by
    rw [show f * (((-1) * 2 * q - 3) + 1) = (-2) * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  refine ⟨⟨⟨hp1.1, H10⟩, H11, hp6.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H11, H12⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.arctanh ic H11 rfl⟩, ?_⟩
  have hx1 : a + b * I.fn .arctanh (c * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : ((-1) * 2 * q - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * q - 3) + 1 = (-2) * (q + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * q - 3) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(c * x) ^ 2 = D2 at *
  generalize eD3 : ((-1) * 2 * q - 3) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule81_listRule73_corrected_fractional_real : rule81_listRule73_corrected.HoldsF .real :=
    rule81_listRule73_corrected_reduction Laws.real .real

theorem rule81_listRule73_corrected_fractional_complex : rule81_listRule73_corrected.HoldsF
    .complex := rule81_listRule73_corrected_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule78_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule78.conditions rule78.body rule78.result rule78.integrals := by
  refine L.reduction (derivative% rule78) rfl (by decide) fun env hc x hF => ?_
  simp only [rule78, OSR.Toolkit.Statements.lp49HyperRules_mul,
      OSR.Toolkit.Statements.lp49HyperRules_pow, OSR.Toolkit.Statements.lp49HyperRules_add,
      OSR.Rubi.S7_3_4.lp49HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, Ho2⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2 *
      (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1 + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1 + -1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 2) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 2) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : c * d * ((-1) * 2 * (q + 1)) ^ 2 ≠ 0 := by
    rw [show c * d * ((-1) * 2 * (q + 1)) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : c ^ 2 * d * ((-1) * 2 * (q + 1)) ≠ 0 := by
    rw [show c ^ 2 * d * ((-1) * 2 * (q + 1)) = (-2) * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (pow_ne_zero _ hn1)
  have hn6 : ((-1) * 2 * (q + 1)) ^ 2 ≠ 0 := by
    rw [show ((-1) * 2 * (q + 1)) ^ 2 = 4 * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn3)
  refine ⟨⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, hp9.1⟩, ⟨hp10.1, hp1.1⟩, ⟨H3, H4⟩, H5⟩, ⟨⟨⟨⟨⟨⟨⟨H1, hp1.1⟩, ⟨H3,
      H4⟩, hp2.1⟩, hn4⟩, ⟨⟨hp3.1, hp1.1⟩, ⟨H3, H4⟩, H5⟩, hn5⟩, hn6⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H4 rfl, fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn7 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn8 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn9 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn11 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn9) (hn10)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn8))
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule78_fractional_real : rule78.HoldsF .real := rule78_reduction Laws.real .real .real

theorem rule78_fractional_complex : rule78.HoldsF .complex :=
    rule78_reduction Laws.complex .complex .complex

theorem rule90_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule90.conditions rule90.body rule90.result rule90.integrals := by
  refine L.reduction (derivative% rule90) rfl (by decide) fun env hc x hF => ?_
  simp only [rule90, OSR.Toolkit.Statements.lp48HyperRules_mul,
      OSR.Toolkit.Statements.lp48HyperRules_pow, OSR.Toolkit.Statements.lp48HyperRules_add,
      OSR.Rubi.S7_3_4.lp48HyperRules_atanh, OSR.Toolkit.Statements.lp48HyperRules_root, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, Ho1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H1, ⟨H2, H3⟩, H4⟩, H5, H6⟩ := hF
  have hn1 := L.of_root_ne H5 H6
  have hp1 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f * x)⁻¹) 1
      (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1 * 1 + -1) (r := P.pow (f * x) m *
      ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1
      (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : d ≠ 0 := fun h => hn1 (by linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn4 : c ≠ 0 := fun h => H2 (by linear_combination x * h)
  have hn5 : c ^ 2 * d * m ≠ 0 := by
    rw [show c ^ 2 * d * m = d * m * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (hn3)) (pow_ne_zero _ hn4)
  have hn6 : c * m ≠ 0 := by
    rw [show c * m = c * m by ring]
    exact mul_ne_zero (hn4) (hn3)
  have hn7 : c ^ 2 * m ≠ 0 := by
    rw [show c ^ 2 * m = m * c ^ 2 by ring]
    exact mul_ne_zero (hn3) (pow_ne_zero _ hn4)
  refine ⟨⟨⟨⟨hp1.1, ⟨H2, H3⟩, hp4.1⟩, H5, H6⟩, ⟨hp5.1, ⟨H2, H3⟩, H4⟩, H5, H6⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H5⟩,
      ⟨H2, H3⟩, H4⟩, hn5⟩, hn6⟩, hn7⟩, fun _ => hn1, fun _ => FnDeriv.arctanh ic H3 rfl⟩, ?_⟩
  have hn8 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn9 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn10 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn11 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn12 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn10) (hn11)) (mul_ne_zero (pow_ne_zero _ hn4)
        (pow_ne_zero _ hn9))
  have hs1 := L.root_sq _ H5
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  have hn13 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn10)) (hn11)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn13
  obtain rfl : d = X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) := (eq_div_iff hd_hs1).2
      (by linear_combination -hs1)
  generalize eD1 : X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X4 ^ 2 /
      (-(c ^ 2 * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule90_fractional_real : rule90.HoldsF .real := rule90_reduction Laws.real .real .real

theorem rule90_fractional_complex : rule90.HoldsF .complex :=
    rule90_reduction Laws.complex .complex .complex

theorem rule98_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule98.conditions rule98.body rule98.result rule98.integrals := by
  refine L.reduction (derivative% rule98) rfl (by decide) fun env hc x hF => ?_
  simp only [rule98, OSR.Toolkit.Statements.lp48HyperRules_mul,
      OSR.Toolkit.Statements.lp48HyperRules_pow, OSR.Toolkit.Statements.lp48HyperRules_add,
      OSR.Rubi.S7_3_4.lp48HyperRules_atanh, OSR.Toolkit.Statements.lp48HyperRules_root, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : x ≠ 0 := fun h => H1 (by linear_combination c * h)
  have hn2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => H5
      (by linear_combination x ^ 2 * h)
  have hn3 := L.of_root_ne H4 hn2
  have hn4 : d ≠ 0 := fun h => hn3 (by linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn7 : c ≠ 0 := fun h => H1 (by linear_combination x * h)
  have hn6 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H2) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn8 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H2) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn6)) (hn8)
  have hn10 : x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = x * I.root (d +
        (-(c ^ 2 * d)) * x ^ 2) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne H4 hn9))
  have hn11 : d * x ≠ 0 := by
    rw [show d * x = d * x by ring]
    exact mul_ne_zero (hn4) (hn1)
  refine ⟨⟨⟨⟨H1, H2⟩, hp2.1⟩, H4, hn10⟩, ⟨⟨⟨H4, ⟨H1, H2⟩, H3⟩, hn11⟩, fun _ => hn3,
      fun _ => FnDeriv.arctanh ic H2 rfl⟩, ?_⟩
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne H4 hn9)
  have hx2 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn12 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn6) (hn8)) (mul_ne_zero (pow_ne_zero _ hn7)
        (pow_ne_zero _ hn1))
  have hs1 := L.root_sq _ H4
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  have hn13 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn6)) (hn8)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn13
  obtain rfl : d = X3 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) := (eq_div_iff hd_hs1).2
      (by linear_combination -hs1)
  generalize eD1 : X3 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X3 ^ 2 /
      (-(c ^ 2 * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule98_fractional_real : rule98.HoldsF .real := rule98_reduction Laws.real .real

theorem rule98_fractional_complex : rule98.HoldsF .complex := rule98_reduction Laws.complex .complex

theorem rule100_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule100.conditions rule100.body rule100.result rule100.integrals :=
        by
  refine L.reduction (derivative% rule100) rfl (by decide) fun env hc x hF => ?_
  simp only [rule100, OSR.Toolkit.Statements.lp49HyperRules_mul,
      OSR.Toolkit.Statements.lp49HyperRules_pow, OSR.Toolkit.Statements.lp49HyperRules_add,
      OSR.Rubi.S7_3_4.lp49HyperRules_atanh, OSR.Toolkit.Statements.lp49HyperRules_root, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, Ho1, H1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H2, ⟨H3, H4⟩, H5⟩, H6, H7⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * (f * x) ^ 2) 1 2 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : d ≠ 0 := fun h => hn1 (by linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination x * h)
  have hn4 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : d * f * (m + 1) ≠ 0 := by
    rw [show d * f * (m + 1) = d * f * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (hn3)) (hn4)
  have hn6 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (hn3) (hn4)
  have hn7 : f ^ 2 * (m + 1) ≠ 0 := by
    rw [show f ^ 2 * (m + 1) = (m + 1) * f ^ 2 by ring]
    exact mul_ne_zero (hn4) (pow_ne_zero _ hn3)
  refine ⟨⟨⟨⟨hp1.1, ⟨H3, H4⟩, hp4.1⟩, H6, H7⟩, ⟨hp5.1, ⟨H3, H4⟩, H5⟩, H6, H7⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩,
      ⟨H3, H4⟩, H5⟩, hn5⟩, hn6⟩, hn7⟩, fun _ => hn1, fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn8 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn9 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination f * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn10 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn11 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn12 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn10) (hn11)) (mul_ne_zero (pow_ne_zero _ hn8)
        (pow_ne_zero _ hn9))
  have hn13 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  have hn14 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn10)) (hn11)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn14
  obtain rfl : d = X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) := (eq_div_iff hd_hs1).2
      (by linear_combination -hs1)
  generalize eD1 : X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X4 ^ 2 /
      (-(c ^ 2 * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  generalize eD4 : m + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule100_fractional_real : rule100.HoldsF .real := rule100_reduction Laws.real .real .real

theorem rule100_fractional_complex : rule100.HoldsF .complex :=
    rule100_reduction Laws.complex .complex .complex

end

end OSR.Rubi.S7_3_4
