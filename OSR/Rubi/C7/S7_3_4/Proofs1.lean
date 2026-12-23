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
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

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

/-- Definedness supplies the nonzero division parameters, including the scale
of a negative monomial. The square equality alone would allow zero slopes. -/
theorem rule2_real : rule2.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule2.conditions rule2.body rule2.result rule2.integrals
  intro env gs t source
  have gi := gs _ (show rule2.conditions[0]! ∈ rule2.conditions by simp [rule2])
  have gp := gs _ (show rule2.conditions[1]! ∈ rule2.conditions by simp [rule2])
  have ge := gs _ (show rule2.conditions[2]! ∈ rule2.conditions by simp [rule2])
  have gm := gs _ (show rule2.conditions[3]! ∈ rule2.conditions by simp [rule2])
  norm_num [rule2, Cond.Holds, Defined, eval, Interp.real] at gi gp ge gm
  obtain ⟨p,hp⟩ := gi
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule2, Defined, eval, Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have negm : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by rwa [←em])
  have hM : intValue? (env "m" + -1) = some (m-1) := (intValue?_eq _ _).2 (by rw [em]; push_cast;ring)
  have atT := source.self_of_nhds
  norm_num [rule2, Defined,eval,Interp.real,hp,hm] at atT
  have hc : env "c" ≠ 0 := by tauto
  have den : env "d"+env "e"*t ≠ 0 := by tauto
  have he : env "e" ≠ 0 := by
    intro ez
    have cz : (env "c" * env "d") ^ 2 = 0 := by rw [mul_pow]; simpa [ez] using ge
    have dz : env "d"=0 := by simpa [hc] using cz
    simp [dz,ez] at den
  have hd : env "d" ≠ 0 := by
    intro dz
    simp [dz,he] at ge
  
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule2,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;>
      norm_num [rule2,Defined,eval,Interp.real,hm,hM,hp] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rule2,Defined,eval,recEnv,Interp.real,he,hd]
  · have s₁ := slopes _ (show rule2.integrals[0]! ∈ rule2.integrals by simp [rule2])
    have s₂ := slopes _ (show rule2.integrals[1]! ∈ rule2.integrals by simp [rule2])
    norm_num [rule2,eval,recEnv,Interp.real,hM,hm,hp] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "f"*(env "e")⁻¹)).add (s₂.const_mul (env "d"*env "f"*(env "e")⁻¹)).neg).congr_deriv
    have scale : (env "f"*t)^(m-1)*(env "f"*t)=(env "f"*t)^m := by
      by_cases z:env "f"*t=0
      · simp [z,zero_zpow _ (by omega : m≠0)]
      · rw [← zpow_add_one₀ z];congr 1;omega
    rw [←scale]
    field_simp [he,den]
    ring

/-- Definedness supplies the nonzero division parameters, including the scale
of a negative monomial. The square equality alone would allow zero slopes. -/
theorem rule6_real : rule6.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule6.conditions rule6.body rule6.result rule6.integrals
  intro env gs t source
  have gi := gs _ (show rule6.conditions[0]! ∈ rule6.conditions by simp [rule6])
  have gp := gs _ (show rule6.conditions[1]! ∈ rule6.conditions by simp [rule6])
  have ge := gs _ (show rule6.conditions[2]! ∈ rule6.conditions by simp [rule6])
  have gm := gs _ (show rule6.conditions[3]! ∈ rule6.conditions by simp [rule6])
  norm_num [rule6, Cond.Holds, Defined, eval, Interp.real] at gi gp ge gm
  obtain ⟨p,hp⟩ := gi
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule6, Defined, eval, Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have negm : m < -1 := by exact_mod_cast (show (m:ℝ) < -1 by rwa [←em])
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast;ring)
  have atT := source.self_of_nhds
  norm_num [rule6, Defined,eval,Interp.real,hp,hm] at atT
  have hc : env "c" ≠ 0 := by tauto
  have den : env "d"+env "e"*t ≠ 0 := by tauto
  have he : env "e" ≠ 0 := by
    intro ez
    have cz : (env "c" * env "d") ^ 2 = 0 := by rw [mul_pow]; simpa [ez] using ge
    have dz : env "d"=0 := by simpa [hc] using cz
    simp [dz,ez] at den
  have hd : env "d" ≠ 0 := by
    intro dz
    simp [dz,he] at ge
  have hf : env "f" ≠ 0 := by grind
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule6,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;>
      norm_num [rule6,Defined,eval,Interp.real,hm,hM,hp] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rule6,Defined,eval,recEnv,Interp.real,he,hd,hf]
  · have s₁ := slopes _ (show rule6.integrals[0]! ∈ rule6.integrals by simp [rule6])
    have s₂ := slopes _ (show rule6.integrals[1]! ∈ rule6.integrals by simp [rule6])
    norm_num [rule6,eval,recEnv,Interp.real,hM,hm,hp] at s₁ s₂ ⊢
    apply ((s₁.const_mul ((env "d")⁻¹)).add (s₂.const_mul (env "e"*((env "f")⁻¹*(env "d")⁻¹))).neg).congr_deriv
    have scale : (env "f"*t)^(m+1)=(env "f"*t)^m*(env "f"*t) := zpow_add_one₀ (by simp;grind) _
    rw [scale]
    field_simp [hf,hd,den]
    ring_nf
    have nz : t*env "e"+env "d"≠0 := by simpa only [mul_comm,add_comm] using den
    field_simp [nz]
    ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule14_real : rule14.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule14.conditions rule14.body rule14.result rule14.integrals
  intro env gs t source
  have gE := gs _ (show rule14.conditions[0]! ∈ rule14.conditions by simp [rule14])
  have gQ := gs _ (show rule14.conditions[1]! ∈ rule14.conditions by simp [rule14])
  norm_num [rule14,Defined,eval,Interp.real,Cond.Holds] at gE gQ
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [rule14,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hK : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by rwa [←eq])
  have shift : intValue? (env "q"+(-1))=some (k-1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule14.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule14,Defined,eval,Interp.real,hq] at h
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
  have hden : 2*env "q"+1≠0 := by linarith
  have qNZ := gQ.ne'
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule14,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [rule14,Defined,eval,Interp.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rule14,Defined,eval,Interp.real,recEnv,hq,shift,hden,hc,qNZ] at h ⊢
    grind
  · have sr := slopes _ (show rule14.integrals[0]! ∈ rule14.integrals by simp [rule14])
    norm_num [rule14,Defined,eval,Interp.real,recEnv,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k) (env "d"+env "e"*t^2) (Or.inr (by omega))).comp t qSlope
    have ans := (((pSlope.const_mul ((env "b"))).mul_const ((2*(env "c")*(env "q")*(2*(env "q")+1))⁻¹)).add ((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "q")+1)⁻¹))).add (sr.const_mul (2*(env "d")*(env "q")*(2*(env "q")+1)⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := Toolkit.zpow_eq_zpow_sub_one_mul (env "d"+env "e"*t^2) k hK
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^(k-1) = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,qNZ]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule16_real : rule16.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule16.conditions rule16.body rule16.result rule16.integrals
  intro env gs t source
  have gE := gs _ (show rule16.conditions[0]! ∈ rule16.conditions by simp [rule16])
  norm_num [rule16,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  have gq := gs _ (show rule16.conditions[1]! ∈ rule16.conditions by simp [rule16])
  norm_num [rule16,Defined,eval,Interp.real,Cond.Holds] at gq
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rule16,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have kq : 0 < q := by exact_mod_cast (show (0:ℝ)<(q:ℝ) by rwa [←eq])
  have hq1 : intValue? (env "q" + (-1))=some (q-1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have gp := gs _ (show rule16.conditions[2]! ∈ rule16.conditions by simp [rule16])
  norm_num [rule16,Defined,eval,Interp.real,Cond.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule16,Defined,eval,Interp.real,hp,hq,hq1] at hs
  have ep := (intValue?_eq _ _).1 hp
  have kp : 1 < p := by exact_mod_cast (show (1:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have hp2 : intValue? (env "p" + (-2))=some (p-2) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule16.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule16,Defined,eval,Interp.real,hq,hq1,hp,hp1,hp2] at h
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
  have hden : 2*env "q"+1≠0 := by linarith
  have qNZ := gq.ne'
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rule16,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule16,Defined,eval,Interp.real,hq,hq1,hp,hp1,hp2,hden,qNZ,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule16,Defined,eval,Interp.real,recEnv,hq,hq1,hp,hp1,hp2,hden,qNZ,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rule16.integrals[0]! ∈ rule16.integrals by simp [rule16])
    have s2 := slopes _ (show rule16.integrals[1]! ∈ rule16.integrals by simp [rule16])
    norm_num [rule16,Defined,eval,Interp.real,recEnv,hq,hq1,hp,hp1,hp2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have aP1 := (hasDerivAt_zpow (p-1) ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have qP := (hasDerivAt_zpow q ((env "d")+(env "e")*t^2) (Or.inr (by omega))).comp t qSlope
    have first := ((qP.const_mul ((env "b")*(env "p"))).mul aP1).mul_const (2*(env "c")*(env "q")*(2*(env "q")+1))⁻¹
    have second := (((hasDerivAt_id' t).mul qP).mul aP).mul_const (2*(env "q")+1)⁻¹
    have ans := ((first.add second).add (s1.const_mul (2*(env "d")*(env "q")*(2*(env "q")+1)⁻¹))).add (s2.const_mul (-(env "b")^2*(env "d")*(env "p")*((env "p")-1)*(2*(env "q")*(2*(env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg] ; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←ep]
      rw [show p + -2=p + -1 + -1 by ring]
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p (by omega)
      have a2 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (p-1) (by omega)
      have q1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "d")+(env "e")*t^2) q kq
      simp only [sub_eq_add_neg] at a1 a2 q1
      rw [a1,a2,q1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1 + -1) = R
      generalize ((env "d")+(env "e")*t^2)^(q + -1) = S
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,qNZ,hden]
      ring_nf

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_1_r21 with non-degeneracy conditions (numerically checked) -/
def rule1_listRule21Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r21_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10006
  description := "RUBI 7.3.1 #21"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#21"

/-- integration.rubi_7_3_1_r29 with non-degeneracy conditions (numerically checked) -/
def rule13_listRule29Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r29_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)]
  priority := 10008
  description := "RUBI 7.3.1 #29"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:29" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#29"

/-- integration.rubi_7_3_1_r31 with non-degeneracy conditions (numerically checked) -/
def rule15_listRule31Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r31_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "q") (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)]
  priority := 10009
  description := "RUBI 7.3.1 #31"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:31" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#31"

/-- integration.rubi_7_3_1_r35 with non-degeneracy conditions (numerically checked) -/
def rule21_listRule35Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r35_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:35"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10010
  description := "RUBI 7.3.1 #35"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:35" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#35"

/-- integration.rubi_7_3_1_r36 with non-degeneracy conditions (numerically checked) -/
def rule22_listRule36Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r36_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:36"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15405
  description := "RUBI 7.3.1 #36"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:36" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#36"

/-- integration.rubi_7_3_1_r39 with non-degeneracy conditions (numerically checked) -/
def rule25_listRule39Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r39_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sech (.var "x"))))]
  substs := [("I1", (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0)]
  priority := 19312
  description := "RUBI 7.3.1 #39"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:39" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#39"

/-- integration.rubi_7_3_4_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_listRule1_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r1_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10107
  description := "RUBI 7.3.4 #1"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#1"

/-- integration.rubi_7_3_4_r11 with non-degeneracy conditions (numerically checked) -/
def rule15_listRule11_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r11_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "q") (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)]
  priority := 10109
  description := "RUBI 7.3.4 #11"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:11" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#11"

/-- integration.rubi_7_3_4_r15 with non-degeneracy conditions (numerically checked) -/
def rule21_listRule15_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r15_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10112
  description := "RUBI 7.3.4 #15"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#15"

/-- integration.rubi_7_3_4_r16 with non-degeneracy conditions (numerically checked) -/
def rule22_listRule16_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r16_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15206
  description := "RUBI 7.3.4 #16"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#16"

/-- integration.rubi_7_3_4_r19 with non-degeneracy conditions (numerically checked) -/
def rule25_listRule19_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r19_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sech (.var "x"))))]
  substs := [("I1", (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0)]
  priority := 19637
  description := "RUBI 7.3.4 #19"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:19" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#19"

/-- integration.rubi_7_3_4_r9 with non-degeneracy conditions (numerically checked) -/
def rule13_listRule9_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r9_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)]
  priority := 10131
  description := "RUBI 7.3.4 #9"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#9"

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

theorem rule5_listRule5_real : rule5_listRule5.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5_listRule5.conditions rule5_listRule5.body rule5_listRule5.result rule5_listRule5.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule5_listRule5, Defined, eval, Interp.real, hk_m, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule5_listRule5, Defined, eval, Interp.real, hk_m, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have hkm : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule5_listRule5])
    simp [Cond.Holds, Defined, eval, Interp.real, h_m] at h; exact_mod_cast h
  have hkp : 0 < kp := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule5_listRule5])
    simp [Cond.Holds, Defined, eval, Interp.real, h_p] at h; exact_mod_cast h
  have heq : env "e" ^ 2 = env "c" ^ 2 * env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rule5_listRule5])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h; linear_combination -h
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_listRule5.body →
      env "f" ≠ 0 ∧ w ≠ 0 ∧ env "d" + env "e" * w ≠ 0 ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rule5_listRule5, Defined, eval, Interp.real, hk_m, hk_p, i2, im1, show km < 0 by omega, show ¬ kp < 0 by omega] at h
    first | tauto | (trace_state; sorry)
  obtain ⟨hf0, ht0, hde, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0
    have he : env "e" = 0 := by
      have : env "e" ^ 2 = 0 := by rw [heq, h0]; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    apply hde; rw [h0, he]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5_listRule5, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, Interp.real, hk_m, hk_p, em1, i2, im1, show ¬ kp < 0 by omega] at hw ⊢
      first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule5_listRule5, Defined, eval, recEnv, Interp.real, i2, im1, hd0, hf0]
  · simp only [rule5_listRule5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule5_listRule5.integrals.map (·.1)) Φ "x" w) rule5_listRule5.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d" * env "f")⁻¹ * Φ "I2" w := by
      funext w; simp [rule5_listRule5, eval, recEnv, Interp.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule5_listRule5, eval, Interp.real, hk_m, hk_p, em1, i2, im1]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    rw [zpow_add_one₀ hft km]
    generalize (env "f" * t) ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    field_simp
    ring

theorem rule5_listRule25Section7_3_1_real : rule5_listRule25Section7_3_1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5_listRule25Section7_3_1.conditions rule5_listRule25Section7_3_1.body rule5_listRule25Section7_3_1.result rule5_listRule25Section7_3_1.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule5_listRule25Section7_3_1, Defined, eval, Interp.real, hk_m, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule5_listRule25Section7_3_1, Defined, eval, Interp.real, hk_m, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have hkm : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule5_listRule25Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, h_m] at h; exact_mod_cast h
  have hkp : 0 < kp := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule5_listRule25Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, h_p] at h; exact_mod_cast h
  have heq : env "e" ^ 2 = env "c" ^ 2 * env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rule5_listRule25Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h; linear_combination -h
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_listRule25Section7_3_1.body →
      env "f" ≠ 0 ∧ w ≠ 0 ∧ env "d" + env "e" * w ≠ 0 ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rule5_listRule25Section7_3_1, Defined, eval, Interp.real, hk_m, hk_p, i2, im1, show km < 0 by omega, show ¬ kp < 0 by omega] at h
    first | tauto | (trace_state; sorry)
  obtain ⟨hf0, ht0, hde, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0
    have he : env "e" = 0 := by
      have : env "e" ^ 2 = 0 := by rw [heq, h0]; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    apply hde; rw [h0, he]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5_listRule25Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, Interp.real, hk_m, hk_p, em1, i2, im1, show ¬ kp < 0 by omega] at hw ⊢
      first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule5_listRule25Section7_3_1, Defined, eval, recEnv, Interp.real, i2, im1, hd0, hf0]
  · simp only [rule5_listRule25Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule5_listRule25Section7_3_1.integrals.map (·.1)) Φ "x" w) rule5_listRule25Section7_3_1.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d" * env "f")⁻¹ * Φ "I2" w := by
      funext w; simp [rule5_listRule25Section7_3_1, eval, recEnv, Interp.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule5_listRule25Section7_3_1, eval, Interp.real, hk_m, hk_p, em1, i2, im1]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    rw [zpow_add_one₀ hft km]
    generalize (env "f" * t) ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    field_simp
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

theorem rule21_listRule35Section7_3_1_nondegenerate_real : rule21_listRule35Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule21_listRule35Section7_3_1_nondegenerate.conditions rule21_listRule35Section7_3_1_nondegenerate.body
    rule21_listRule35Section7_3_1_nondegenerate.result
  intro env hc t hF
  have hW : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
      (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule21_listRule35Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule21_listRule35Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule21_listRule35Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule21_listRule35Section7_3_1_nondegenerate.body →
      (-1 < env "c" * w ∧ env "c" * w < 1) ∧
        (k < 0 → env "a" + env "b" * Real.artanh (env "c" * w) ≠ 0) := by
    intro w h
    simp [rule21_listRule35Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule21_listRule35Section7_3_1_nondegenerate, Defined, eval, Interp.real, e1, Toolkit.intValue_real_neg_one, hb, hcz, hd, hp1, h.1.1, h.1.2]
    intro hk
    exact h.2 (by omega)
  · have ht := hD t hF.self_of_nhds
    set U := env "a" + env "b" * Real.artanh (env "c" * t) with hU
    have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule21_listRule35Section7_3_1_nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (k + 1) *
          (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹ := by
      funext w; simp [rule21_listRule35Section7_3_1_nondegenerate, eval, Interp.real, e1, Toolkit.intValue_real_neg_one]
    have hE : eval Interp.real (Function.update env "x" t) rule21_listRule35Section7_3_1_nondegenerate.body =
        U ^ k * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rule21_listRule35Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hU]
    rw [hfun, hE]
    have hz : U ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem ht.1.1 ht.1.2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine (((hasDerivAt_zpow (k + 1) U hz).comp t hM).mul_const _).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    have hne : 1 - (env "c" * t) ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith [ht.1.1, ht.1.2])).ne'
    have hden : env "d" + env "e" * t ^ 2 = env "d" * (1 - (env "c" * t) ^ 2) := by
      linear_combination t ^ 2 * hrel
    rw [hk1, hden]
    generalize U ^ k = P
    field_simp

theorem rule21_listRule15_nondegenerate_real : rule21_listRule15_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule21_listRule15_nondegenerate.conditions rule21_listRule15_nondegenerate.body
    rule21_listRule15_nondegenerate.result
  exact rule21_listRule35Section7_3_1_nondegenerate_real

theorem rule22_listRule36Section7_3_1_nondegenerate_real : rule22_listRule36Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule22_listRule36Section7_3_1_nondegenerate.conditions rule22_listRule36Section7_3_1_nondegenerate.body
    rule22_listRule36Section7_3_1_nondegenerate.result
  intro env hc t hF
  have hW : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
      (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule22_listRule36Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule22_listRule36Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule22_listRule36Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule22_listRule36Section7_3_1_nondegenerate.body →
      w ≠ 0 ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) ∧
        (k < 0 → env "a" + env "b" * Real.artanh (w⁻¹ * (env "c")⁻¹) ≠ 0) := by
    intro w h
    simp [rule22_listRule36Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule22_listRule36Section7_3_1_nondegenerate, Defined, eval, Interp.real, e1, Toolkit.intValue_real_neg_one, hb, hcz, hd, hp1, h.1,
      h.2.1.1, h.2.1.2]
    intro hk
    exact h.2.2 (by omega)
  · have ht := hD t hF.self_of_nhds
    have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht.1
    have hinv : (env "c" * t)⁻¹ = t⁻¹ * (env "c")⁻¹ := mul_inv_rev _ _
    have h1 : -1 < (env "c" * t)⁻¹ := by rw [hinv]; exact ht.2.1.1
    have h2 : (env "c" * t)⁻¹ < 1 := by rw [hinv]; exact ht.2.1.2
    set U := env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ with hU
    have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule22_listRule36Section7_3_1_nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (k + 1) *
          (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹ := by
      funext w; simp [rule22_listRule36Section7_3_1_nondegenerate, eval, Interp.real, e1, Toolkit.intValue_real_neg_one]
    have hE : eval Interp.real (Function.update env "x" t) rule22_listRule36Section7_3_1_nondegenerate.body =
        U ^ k * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rule22_listRule36Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hU]
    rw [hfun, hE]
    have hz : U ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (by rw [hU, hinv]; exact ht.2.2 h)
      · exact Or.inr (by omega)
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
      (((hasDerivAt_id' t).const_mul (env "c")).inv hct)).const_mul (env "b")).const_add (env "a")
    refine (((hasDerivAt_zpow (k + 1) U hz).comp t hM).mul_const _).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    have hy2 : ((env "c" * t)⁻¹) ^ 2 < 1 := by nlinarith [h1, h2]
    have hm : (env "c" * t) ^ 2 * ((env "c" * t)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hct, one_pow]
    have hgt : 1 < (env "c" * t) ^ 2 := by nlinarith [hm, hy2, sq_nonneg ((env "c" * t)⁻¹)]
    have hne : 1 - (env "c" * t) ^ 2 ≠ 0 := by linarith
    have hne' : 1 - ((env "c" * t)⁻¹) ^ 2 ≠ 0 := by linarith
    have hden : env "d" + env "e" * t ^ 2 = env "d" * (1 - (env "c" * t) ^ 2) := by
      linear_combination t ^ 2 * hrel
    rw [hk1, hden]
    generalize U ^ k = P
    have ht0 : t ≠ 0 := ht.1
    field_simp
    rw [show env "c" ^ 2 * t ^ 2 - 1 = -(1 - env "c" ^ 2 * t ^ 2) by ring, div_neg, neg_neg]

theorem rule22_listRule16_nondegenerate_real : rule22_listRule16_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule22_listRule16_nondegenerate.conditions rule22_listRule16_nondegenerate.body
    rule22_listRule16_nondegenerate.result
  exact rule22_listRule36Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule13_listRule29Section7_3_1_nondegenerate_real : rule13_listRule29Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule13_listRule29Section7_3_1_nondegenerate.conditions rule13_listRule29Section7_3_1_nondegenerate.body
    rule13_listRule29Section7_3_1_nondegenerate.result rule13_listRule29Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "c" * env "q" * (2 * env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q"))
      (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)) (by simp [rule13_listRule29Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule13_listRule29Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "q" := by
    have h := hc (.gt (.var "q") (.int 0)) (by simp [rule13_listRule29Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨-, hcz⟩, hqz⟩, h2q⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_listRule29Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have hk : 0 < k := by rw [hq] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have e1' : intValue? (env "q" - 1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have e1'' : intValue? (-1 + env "q") = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule13_listRule29Section7_3_1_nondegenerate.body →
      -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rule13_listRule29Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule13_listRule29Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, Interp.real, e1, Toolkit.intValue_real_two, hb.1, hb.2]
    all_goals first | done | (intro h; exfalso; omega)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule13_listRule29Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, hkq, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz, hqz, h2q,
      hb.1, hb.2]
    all_goals first | done | (intro h; exfalso; omega)
  · simp only [rule13_listRule29Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (k - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule13_listRule29Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule13_listRule29Section7_3_1_nondegenerate.result) =
        fun w => env "b" * (env "d" + env "e" * w ^ 2) ^ k *
            (2 * env "c" * env "q" * (2 * env "q" + 1))⁻¹ +
          w * (env "d" + env "e" * w ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * w)) *
            (2 * env "q" + 1)⁻¹ +
          2 * env "d" * env "q" * (2 * env "q" + 1)⁻¹ * Φ "I1" w := by
      funext w; simp [rule13_listRule29Section7_3_1_nondegenerate, eval, recEnv, Interp.real, hkq, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule13_listRule29Section7_3_1_nondegenerate.body =
        (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rule13_listRule29Section7_3_1_nondegenerate, eval, Interp.real, hkq, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hP := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem hc1 hc2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine ((((hP.const_mul (env "b")).mul_const _).add ((((hasDerivAt_id' t).mul hP).mul
      hA).mul_const _)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    have hDk : (env "d" + env "e" * t ^ 2) ^ k =
        (env "d" + env "e" * t ^ 2) ^ (k - 1) * (env "d" + env "e" * t ^ 2) := by
      have := Toolkit.real_zpow_succ_of (env "d" + env "e" * t ^ 2) (k - 1) (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hDk, ← hq]
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
    have hD := Toolkit.one_sub_sq_ne_zero_of_mem hc1 hc2
    have hD' : 1 - env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [mul_pow] at hD
    generalize (env "d" + env "e" * t ^ 2) ^ (k - 1) = P
    generalize Real.artanh (env "c" * t) = T
    rw [he]
    field_simp
    ring

theorem rule13_listRule9_nondegenerate_real : rule13_listRule9_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule13_listRule9_nondegenerate.conditions rule13_listRule9_nondegenerate.body
    rule13_listRule9_nondegenerate.result rule13_listRule9_nondegenerate.integrals
  exact rule13_listRule29Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule1_listRule21Section7_3_1_nondegenerate_real : rule1_listRule21Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_listRule21Section7_3_1_nondegenerate.conditions rule1_listRule21Section7_3_1_nondegenerate.body
    rule1_listRule21Section7_3_1_nondegenerate.result rule1_listRule21Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule1_listRule21Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule1_listRule21Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hmpos : 0 < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule1_listRule21Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_listRule21Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_listRule21Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hj : 0 < j := by rw [hm] at hmpos; exact_mod_cast hmpos
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hk0 : ¬ k < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule1_listRule21Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule1_listRule21Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, hj0, hk0] at h
    tauto
  obtain ⟨hL0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_listRule21Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, Interp.real, em1, hkp, hj1, hk0, hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, hj1, hk0, hB.1, hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    simp [rule1_listRule21Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, he]
  · simp only [rule1_listRule21Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, em1, hkp, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule1_listRule21Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule1_listRule21Section7_3_1_nondegenerate.result) =
        fun w => env "f" * (env "e")⁻¹ * Φ "I1" w +
          -env "d" * env "f" * (env "e")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule1_listRule21Section7_3_1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule1_listRule21Section7_3_1_nondegenerate.body =
        (env "f" * t) ^ j * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          (env "d" + env "e" * t)⁻¹ := by
      simp [rule1_listRule21Section7_3_1_nondegenerate, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have h1 : (env "f" * t) ^ j = (env "f" * t) ^ (j - 1) * (env "f" * t) := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 1) 1 (by omega)
      rwa [show j - 1 + ((1 : ℕ) : ℤ) = j by push_cast; ring, pow_one] at this
    rw [h1]
    generalize (env "f" * t) ^ (j - 1) = P
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R
    field_simp
    ring

theorem rule1_listRule1_nondegenerate_real : rule1_listRule1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_listRule1_nondegenerate.conditions rule1_listRule1_nondegenerate.body
    rule1_listRule1_nondegenerate.result rule1_listRule1_nondegenerate.integrals
  exact rule1_listRule21Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule25_listRule39Section7_3_1_nondegenerate_real : rule25_listRule39Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule25_listRule39Section7_3_1_nondegenerate.conditions
    rule25_listRule39Section7_3_1_nondegenerate.body rule25_listRule39Section7_3_1_nondegenerate.result rule25_listRule39Section7_3_1_nondegenerate.integrals
    rule25_listRule39Section7_3_1_nondegenerate.substs
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule25_listRule39Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hdpos : 0 < env "d" := by
    have h := hc (.gt (.var "d") (.int 0)) (by simp [rule25_listRule39Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule25_listRule39Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW : env "c" * Real.sqrt (env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0))
      (by simp [rule25_listRule39Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, hdpos.le] using h
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_listRule39Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule25_listRule39Section7_3_1_nondegenerate.body →
      -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rule25_listRule39Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨h1, h2⟩ := hD t hF.self_of_nhds
  have hsub : substAt Interp.real env rule25_listRule39Section7_3_1_nondegenerate.substs "x" "I1" t =
      Real.artanh (env "c" * t) := by
    simp [rule25_listRule39Section7_3_1_nondegenerate, substAt, eval, Interp.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule25_listRule39Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rule25_listRule39Section7_3_1_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := hD w hw
      simp [Defined, eval, Interp.real, hw'.1, hw'.2]
    · filter_upwards with u
      simp [Defined, eval, Interp.real, hkp, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule25_listRule39Section7_3_1_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hdpos.le, hW]
    · simp only [rule25_listRule39Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
            Fn.sech (Real.artanh (env "c" * t))) (Real.artanh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkp]
      have h := (hΦ'.comp t (S7_3.hasDerivAt_artanh_mul h1 h2)).const_mul
        (env "c" * Real.sqrt (env "d"))⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule25_listRule39Section7_3_1_nondegenerate.integrals.map (·.1))
            rule25_listRule39Section7_3_1_nondegenerate.substs Φ "x" w) rule25_listRule39Section7_3_1_nondegenerate.result) =
          fun w => (env "c" * Real.sqrt (env "d"))⁻¹ * Φ "I1" (Real.artanh (env "c" * w)) := by
        funext w
        simp [rule25_listRule39Section7_3_1_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval Interp.real (Function.update env "x" t) rule25_listRule39Section7_3_1_nondegenerate.body =
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
            (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
        simp [rule25_listRule39Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      rw [hEF]
      have hmem : env "c" * t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨h1, h2⟩
      have hY : 0 < 1 - (env "c" * t) ^ 2 := by
        have : (env "c" * t) ^ 2 < 1 := by
          rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
        linarith
      have hsech : Fn.sech (Real.artanh (env "c" * t)) = Real.sqrt (1 - (env "c" * t) ^ 2) := by
        rw [Fn.sech, Real.cosh_artanh hmem]
        field_simp
      have hsq : Real.sqrt (env "d" + env "e" * t ^ 2) =
          Real.sqrt (env "d") * Real.sqrt (1 - (env "c" * t) ^ 2) := by
        rw [← Real.sqrt_mul hdpos.le, he']
        congr 1
        ring
      rw [hsech, hsq]
      have hs0 : Real.sqrt (1 - (env "c" * t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hY).ne'
      have hs2 : Real.sqrt (1 - (env "c" * t) ^ 2) ^ 2 = 1 - (env "c" * t) ^ 2 :=
        Real.sq_sqrt hY.le
      have hcz : env "c" ≠ 0 := left_ne_zero_of_mul hW
      have hsd : Real.sqrt (env "d") ≠ 0 := right_ne_zero_of_mul hW
      have hD' : 1 - env "c" ^ 2 * t ^ 2 ≠ 0 := by rw [← mul_pow]; exact hY.ne'
      generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R
      generalize Real.sqrt (1 - (env "c" * t) ^ 2) = s at hs0 hs2 ⊢
      rw [mul_pow] at hs2
      field_simp
      rw [hs2]

theorem rule25_listRule19_nondegenerate_real : rule25_listRule19_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule25_listRule19_nondegenerate.conditions
    rule25_listRule19_nondegenerate.body rule25_listRule19_nondegenerate.result rule25_listRule19_nondegenerate.integrals
    rule25_listRule19_nondegenerate.substs
  exact rule25_listRule39Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule15_listRule31Section7_3_1_nondegenerate_real : rule15_listRule31Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule15_listRule31Section7_3_1_nondegenerate.conditions rule15_listRule31Section7_3_1_nondegenerate.body
    rule15_listRule31Section7_3_1_nondegenerate.result rule15_listRule31Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule15_listRule31Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hqpos : 0 < env "q" := by
    have h := hc (.gt (.var "q") (.int 0)) (by simp [rule15_listRule31Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpgt : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule15_listRule31Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW : 2 * env "c" * env "q" * (2 * env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q"))
      (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))
      (by simp [rule15_listRule31Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and] at hW'
  obtain ⟨⟨hcz, hq0⟩, hq1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_listRule31Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_listRule31Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, hkp] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have hp : env "p" = (l : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hq] at hqpos; exact_mod_cast hqpos
  have hl : 1 < l := by
    have : (1 : ℝ) < l := hp ▸ hpgt
    exact_mod_cast this
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have hl0 : ¬ l < 0 := by omega
  have hl1 : ¬ l - 1 < 0 := by omega
  have hl1' : ¬ l < 1 := by omega
  have hl2 : ¬ l - 2 < 0 := by omega
  have hl2' : ¬ l < 2 := by omega
  have eq1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (l - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep2 : intValue? (env "p" + -2) = some (l - 2) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule15_listRule31Section7_3_1_nondegenerate.body →
      -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rule15_listRule31Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, hkp, hk0, hl0, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15_listRule31Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, Interp.real, eq1, hkp, Toolkit.intValue_real_two, hk1, hl0, hB.1, hB.2]
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, Interp.real, eq1, ep2, Toolkit.intValue_real_two, hk1, hl2, hB.1, hB.2]
  · filter_upwards [hF] with w hw
    have hB := hD w hw
    simp [rule15_listRule31Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, hkq, ep1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz,
      hq0, hq1, hk0, hl1, hl0, hB.1, hB.2]
  · simp only [rule15_listRule31Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (k - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, eq1, hkp, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t ^ 2) ^ (k - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, eq1, ep2, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule15_listRule31Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule15_listRule31Section7_3_1_nondegenerate.result) =
        fun w => env "b" * env "p" * (2 * env "c" * env "q" * (2 * env "q" + 1))⁻¹ *
              ((env "d" + env "e" * w ^ 2) ^ k *
                (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (l - 1)) +
            w * (env "d" + env "e" * w ^ 2) ^ k *
              (env "a" + env "b" * Real.artanh (env "c" * w)) ^ l * (2 * env "q" + 1)⁻¹ +
            2 * env "d" * env "q" * (2 * env "q" + 1)⁻¹ * Φ "I1" w +
            -(env "b" ^ 2 * env "d" * env "p" * (env "p" - 1) *
              (2 * env "q" * (2 * env "q" + 1))⁻¹) * Φ "I2" w := by
      funext w
      simp [rule15_listRule31Section7_3_1_nondegenerate, eval, recEnv, Interp.real, hkq, ep1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval Interp.real (Function.update env "x" t) rule15_listRule31Section7_3_1_nondegenerate.body =
        (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l := by
      simp [rule15_listRule31Section7_3_1_nondegenerate, eval, Interp.real, hkq, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hDq := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t (Toolkit.hasDerivAt_real_even_quadratic_alt (env "d") (env "e") t)
    have hAl1 := (hasDerivAt_zpow (l - 1) _ (Or.inr (by omega))).comp t hA
    have hAl := (hasDerivAt_zpow l _ (Or.inr (by omega))).comp t hA
    refine ((((hDq.mul hAl1).const_mul _).add
      ((((hasDerivAt_id' t).mul hDq).mul hAl).mul_const _)).add (hΦ1'.const_mul _) |>.add
      (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_apply]
    have eD : (env "d" + env "e" * t ^ 2) ^ k =
        (env "d" + env "e" * t ^ 2) ^ (k - 1) * (env "d" + env "e" * t ^ 2) := by
      have := Toolkit.real_zpow_add_natCast (env "d" + env "e" * t ^ 2) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    have eA : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ 2 := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (l - 2) 2 (by omega)
      rwa [show l - 2 + ((2 : ℕ) : ℤ) = l by push_cast; ring] at this
    have eA1 : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (l - 2) 1 (by omega)
      rwa [show l - 2 + ((1 : ℕ) : ℤ) = l - 1 by push_cast; ring, pow_one] at this
    have eA2 : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 1 - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) := by
      rw [show l - 1 - 1 = l - 2 by ring]
    rw [eA2, eD, eA, eA1]
    have hkr : ((k : ℤ) : ℝ) = env "q" := hq.symm
    have hlr : ((l : ℤ) : ℝ) = env "p" := hp.symm
    have hl1r : ((l - 1 : ℤ) : ℝ) = env "p" - 1 := by rw [hp]; push_cast; ring
    rw [hkr, hlr, hl1r]
    have hD' := S7_3.one_sub_sq_mul_ne h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    generalize (env "d" + env "e" * t ^ 2) ^ (k - 1) = P
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [he']
    field_simp
    ring

theorem rule15_listRule11_nondegenerate_real : rule15_listRule11_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule15_listRule11_nondegenerate.conditions rule15_listRule11_nondegenerate.body
    rule15_listRule11_nondegenerate.result rule15_listRule11_nondegenerate.integrals
  exact rule15_listRule31Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #25: splitting into two integrals. -/
theorem rubi731r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule5_listRule25Section7_3_1.conditions
      rule5_listRule25Section7_3_1.body rule5_listRule25Section7_3_1.result
      rule5_listRule25Section7_3_1.integrals := by
  intro env hcs t hF
  simp [rule5_listRule25Section7_3_1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rule5_listRule25Section7_3_1_fractional_real : rule5_listRule25Section7_3_1.HoldsF .real :=
  rubi731r25_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule5_listRule25Section7_3_1_fractional_complex : rule5_listRule25Section7_3_1.HoldsF .complex :=
  rubi731r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.3.1 #35: closed form. -/
theorem rubi731r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" rule21_listRule35Section7_3_1_nondegenerate.conditions
      rule21_listRule35Section7_3_1_nondegenerate.body rule21_listRule35Section7_3_1_nondegenerate.result := by
  intro env hcs t hF
  simp [rule21_listRule35Section7_3_1_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p * (a + b * I.fn Op1.arctanh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbai hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rule21_listRule35Section7_3_1_nondegenerate_fractional_real : rule21_listRule35Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule21_listRule35Section7_3_1_nondegenerate_fractional_complex : rule21_listRule35Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #36: closed form. -/
theorem rubi731r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" rule22_listRule36Section7_3_1_nondegenerate.conditions
      rule22_listRule36Section7_3_1_nondegenerate.body rule22_listRule36Section7_3_1_nondegenerate.result := by
  intro env hcs t hF
  simp [rule22_listRule36Section7_3_1_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hd1.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rule22_listRule36Section7_3_1_nondegenerate_fractional_real : rule22_listRule36Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule22_listRule36Section7_3_1_nondegenerate_fractional_complex : rule22_listRule36Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #29: lowering `q` by 1. -/
theorem rubi731r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13_listRule29Section7_3_1_nondegenerate.conditions
      rule13_listRule29Section7_3_1_nondegenerate.body rule13_listRule29Section7_3_1_nondegenerate.result
      rule13_listRule29Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_listRule29Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q /
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 := by
    rw [K.pow_shift hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule13_listRule29Section7_3_1_nondegenerate_fractional_real : rule13_listRule29Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule13_listRule29Section7_3_1_nondegenerate_fractional_complex : rule13_listRule29Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.1 #21: splitting into two integrals. -/
theorem rubi731r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule1_listRule21Section7_3_1_nondegenerate.conditions
      rule1_listRule21Section7_3_1_nondegenerate.body rule1_listRule21Section7_3_1_nondegenerate.result
      rule1_listRule21Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule1_listRule21Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rule1_listRule21Section7_3_1_nondegenerate_fractional_real : rule1_listRule21Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule1_listRule21Section7_3_1_nondegenerate_fractional_complex : rule1_listRule21Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #31: splitting into two integrals. -/
theorem rubi731r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule15_listRule31Section7_3_1_nondegenerate.conditions
      rule15_listRule31Section7_3_1_nondegenerate.body rule15_listRule31Section7_3_1_nondegenerate.result
      rule15_listRule31Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_listRule31Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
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
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd3.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 2 := by
    rw [K.pow_shift hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q /
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 := by
    rw [K.pow_shift hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = W3 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule15_listRule31Section7_3_1_nondegenerate_fractional_real : rule15_listRule31Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule15_listRule31Section7_3_1_nondegenerate_fractional_complex : rule15_listRule31Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

end OSR.Rubi.S7_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1, OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1, OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_real : OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1, OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1, OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1, OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_real : OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1, OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1, OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1, OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_real : OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1, OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1, OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1, OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_real : OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1, OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1, OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1, OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_real : OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1, OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1_real : OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1, OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1])
      have h1 := h (.gt (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule1_listRule1_fractional_complex : OSR.Rubi.S7_3_4.rule1_listRule1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule1_listRule1, OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule1_listRule1_fractional_real : OSR.Rubi.S7_3_4.rule1_listRule1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule1_listRule1, OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule1_listRule1_real : OSR.Rubi.S7_3_4.rule1_listRule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule1_listRule1, OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule1_listRule21Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule15_listRule11_fractional_complex : OSR.Rubi.S7_3_4.rule15_listRule11.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule15_listRule11, OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule11])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule11])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule11])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule15_listRule11_fractional_real : OSR.Rubi.S7_3_4.rule15_listRule11.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule15_listRule11, OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule11])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule11])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule11])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule15_listRule11_real : OSR.Rubi.S7_3_4.rule15_listRule11.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule15_listRule11, OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule11])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule11])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule15_listRule11])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule15_listRule31Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule21_listRule15_fractional_complex : OSR.Rubi.S7_3_4.rule21_listRule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule21_listRule15, OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule21_listRule15_fractional_real : OSR.Rubi.S7_3_4.rule21_listRule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule21_listRule15, OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule21_listRule15_real : OSR.Rubi.S7_3_4.rule21_listRule15.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule21_listRule15, OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule21_listRule15])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule22_listRule16_fractional_complex : OSR.Rubi.S7_3_4.rule22_listRule16.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule22_listRule16, OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule22_listRule16_fractional_real : OSR.Rubi.S7_3_4.rule22_listRule16.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule22_listRule16, OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule22_listRule16_real : OSR.Rubi.S7_3_4.rule22_listRule16.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule22_listRule16, OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule22_listRule16])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule25_listRule19_real : OSR.Rubi.S7_3_4.rule25_listRule19.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule25_listRule19, OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule25_listRule19])
      have h1 := h (.gt (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule25_listRule19])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule25_listRule19])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule25_listRule39Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule13_listRule9_fractional_complex : OSR.Rubi.S7_3_4.rule13_listRule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule13_listRule9, OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule9])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule9])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule13_listRule9_fractional_real : OSR.Rubi.S7_3_4.rule13_listRule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule13_listRule9, OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule9])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule9])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule13_listRule9_real : OSR.Rubi.S7_3_4.rule13_listRule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule13_listRule9, OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule9])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule9])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule13_listRule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule13_listRule29Section7_3_1_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H10, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_linear Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_linear Laws.complex

theorem rule12_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H10, H11⟩, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_linear Laws.real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, OSR.Toolkit.Statements.lp47HyperRules_mul,
      OSR.Toolkit.Statements.lp47HyperRules_pow, OSR.Toolkit.Statements.lp47HyperRules_add,
      OSR.Rubi.S7_3_4.lp47HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Hg1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1 * 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ≠ 0 := fun h => H2 (by linear_combination x * h)
  have hn2 : 2 * q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : 2 * c * q * (2 * q + 1) ≠ 0 := by
    rw [show 2 * c * q * (2 * q + 1) = 2 * c * q * (2 * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) ((L.root_of_pos _ Hg1).2))
        (hn2)
  have hn4 : 2 * q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp2.1, H2, H3⟩, ⟨⟨⟨⟨H1, hn3⟩, ⟨H1, H2, H3⟩, hn4⟩, hn4⟩,
      fun _ => FnDeriv.arctanh ic H3 rfl⟩, ?_⟩
  have hn5 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hx1 : q ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn6 : x ≠ 0 := fun h => H2 (by linear_combination c * h)
  have hx2 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hn7 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn8 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn7) (hn8)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : 2 * q + 1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_reduction Laws.real .real .real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
    rule14_reduction Laws.complex .complex .complex

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, OSR.Toolkit.Statements.lp48HyperRules_mul,
      OSR.Toolkit.Statements.lp48HyperRules_pow, OSR.Toolkit.Statements.lp48HyperRules_add,
      OSR.Rubi.S7_3_4.lp48HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Hg1, Ho1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1 + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1 * 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 2) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : c ≠ 0 := fun h => H2 (by linear_combination x * h)
  have hn2 : 2 * q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : 2 * c * q * (2 * q + 1) ≠ 0 := by
    rw [show 2 * c * q * (2 * q + 1) = 2 * c * q * (2 * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) ((L.root_of_pos _ Hg1).2))
        (hn2)
  have hn4 : 2 * q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨⟨hp5.1, ⟨H2, H3⟩, H4⟩, hp5.1, ⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H1, ⟨H2, H3⟩, hp1.1⟩, hn3⟩, ⟨H1,
      ⟨H2, H3⟩, H4⟩, hn4⟩, hn4⟩, mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2))
      (hn4)⟩, fun _ => FnDeriv.arctanh ic H3 rfl, fun _ => FnDeriv.arctanh ic H3 rfl⟩, ?_⟩
  have hn5 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hx1 : q ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn6 : x ≠ 0 := fun h => H2 (by linear_combination c * h)
  have hx2 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hx3 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn7 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn8 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn7) (hn8)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  generalize eD4 : 2 * q + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real .real .real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
    rule16_reduction Laws.complex .complex .complex

end

end OSR.Rubi.S7_3_4
