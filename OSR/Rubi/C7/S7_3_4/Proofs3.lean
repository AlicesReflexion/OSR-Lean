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
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule72_real : rule72.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule72.conditions rule72.body rule72.result rule72.integrals
  intro env gs t source
  have gE := gs _ (show rule72.conditions[0]! ∈ rule72.conditions by simp [rule72])
  have gQ := gs _ (show rule72.conditions[1]! ∈ rule72.conditions by simp [rule72])
  norm_num [rule72,Defined,eval,Interp.real,Cond.Holds] at gE gQ
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [rule72,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hK : k < -1 := by exact_mod_cast (show (k:ℝ) < -1 by rwa [←eq])
  have shift : intValue? (env "q"+(1))=some (k+1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule72.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule72,Defined,eval,Interp.real,hq] at h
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
  have base : (env "d"+env "e"*t^2)≠0 := by
    have h:=source.self_of_nhds
    norm_num [rule72,Defined,eval,Interp.real,hq] at h
    grind
  have hd : (env "d")≠0 := by intro z; simp [EE,z] at base
  have hden : env "q"+1≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule72,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [rule72,Defined,eval,Interp.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rule72,Defined,eval,Interp.real,recEnv,hq,shift,hden,hc,hd] at h ⊢
    grind
  · have sr := slopes _ (show rule72.integrals[0]! ∈ rule72.integrals by simp [rule72])
    norm_num [rule72,Defined,eval,Interp.real,recEnv,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k+1) (env "d"+env "e"*t^2) (Or.inl base)).comp t qSlope
    have ans := (((pSlope.const_mul (-(env "b"))).mul_const ((4*(env "c")^3*(env "d")*((env "q")+1)^2)⁻¹)).add (((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "c")^2*(env "d")*((env "q")+1))⁻¹)).neg)).add (sr.const_mul ((2*(env "c")^2*(env "d")*((env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := zpow_add_one₀ base k
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^k = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,hd]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule76_real : rule76.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule76.conditions rule76.body rule76.result rule76.integrals
  intro env gs t source
  have g0 := gs _ (show rule76.conditions[0]! ∈ rule76.conditions by simp [rule76])
  norm_num [rule76,Defined,eval,Interp.real,Cond.Holds] at g0
  have g1 := gs _ (show rule76.conditions[1]! ∈ rule76.conditions by simp [rule76])
  norm_num [rule76,Defined,eval,Interp.real,Cond.Holds] at g1
  have g2 := gs _ (show rule76.conditions[2]! ∈ rule76.conditions by simp [rule76])
  norm_num [rule76,Defined,eval,Interp.real,Cond.Holds] at g2
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rule76,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hq1 : intValue? (env "q" + (1))=some (q+(1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule76,Defined,eval,Interp.real,hm,hq,hq1] at hs
  have em := (intValue?_eq _ _).1 hm
  have hm1 : intValue? (env "m" + (-1))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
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
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule76.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule76,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2] at h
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
    norm_num [rule76,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rule76,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    norm_num [rule76,Defined,eval,Interp.real,hq,hq1,hm,hm1,hm2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule76,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rule76.integrals[0]! ∈ rule76.integrals by simp [rule76])
    norm_num [rule76,Defined,eval,Interp.real,recEnv,hq,hq1,hm,hm1,hm2] at s1  ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have q1 := (hasDerivAt_zpow (q+1) ((env "d")+(env "e")*t^2) (Or.inl base)).comp t qSlope
    have w1 := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have w0 := (hasDerivAt_zpow m ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have first := ((w0.const_mul (-(env "b"))).mul q1).mul_const ((env "c")*(env "d")*(env "m")^2)⁻¹
    have second := (((w1.const_mul ((env "f"))).mul q1).mul aSlope).mul_const ((env "c")^2*(env "d")*(env "m"))⁻¹
    have ans := (first.add second).add (s1.const_mul (-(env "f")^2*((env "m")-1)*((env "c")^2*(env "d")*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←em]
      have wA := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) m (by omega)
      have wB := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) (m-1) (by omega)
      have qA := zpow_add_one₀ base q
      simp only [sub_eq_add_neg] at wA wB
      rw [show m + -2 = m + -1 + -1 by ring,wA,wB,qA]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      simp only [show q+1 + -1=q by ring]
      generalize ((env "d")+(env "e")*t^2)^q = V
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_1_r65 with non-degeneracy conditions (numerically checked) -/
def rule53_listRule65Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r65_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 10016
  description := "RUBI 7.3.1 #65"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:65" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#65"

/-- integration.rubi_7_3_1_r66 with non-degeneracy conditions (numerically checked) -/
def rule54_listRule66Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r66_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 15225
  description := "RUBI 7.3.1 #66"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:66" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#66"

/-- integration.rubi_7_3_1_r67 with non-degeneracy conditions (numerically checked) -/
def rule55_listRule67Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r67_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 10017
  description := "RUBI 7.3.1 #67"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:67" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#67"

/-- integration.rubi_7_3_1_r68 with non-degeneracy conditions (numerically checked) -/
def rule56_listRule68Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r68_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 15213
  description := "RUBI 7.3.1 #68"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:68" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#68"

/-- integration.rubi_7_3_1_r69 with non-degeneracy conditions (numerically checked) -/
def rule57_listRule69Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r69_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10018
  description := "RUBI 7.3.1 #69"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:69" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#69"

/-- integration.rubi_7_3_1_r70 with non-degeneracy conditions (numerically checked) -/
def rule58_listRule70Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r70_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15202
  description := "RUBI 7.3.1 #70"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:70" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#70"

/-- integration.rubi_7_3_1_r73 with non-degeneracy conditions (numerically checked) -/
def rule61_listRule73Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r73_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10019
  description := "RUBI 7.3.1 #73"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:73" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#73"

/-- integration.rubi_7_3_1_r74 with non-degeneracy conditions (numerically checked) -/
def rule62_listRule74Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r74_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15406
  description := "RUBI 7.3.1 #74"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:74" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#74"

/-- integration.rubi_7_3_1_r79 with non-degeneracy conditions (numerically checked) -/
def rule67_listRule79Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r79_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10021
  description := "RUBI 7.3.1 #79"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:79" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#79"

/-- integration.rubi_7_3_1_r80 with non-degeneracy conditions (numerically checked) -/
def rule68_listRule80Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r80_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:80"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15226
  description := "RUBI 7.3.1 #80"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:80" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#80"

/-- integration.rubi_7_3_1_r82 with non-degeneracy conditions (numerically checked) -/
def rule70_listRule82Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r82_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:82"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)]
  priority := 15214
  description := "RUBI 7.3.1 #82"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:82" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#82"

/-- integration.rubi_7_3_1_r83 with non-degeneracy conditions (numerically checked) -/
def rule71_listRule83Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r83_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10023
  description := "RUBI 7.3.1 #83"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:83" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#83"

/-- integration.rubi_7_3_1_r85 with non-degeneracy conditions (numerically checked) -/
def rule73_listRule85Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r85_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:85"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10024
  description := "RUBI 7.3.1 #85"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:85" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#85"

/-- integration.rubi_7_3_1_r86 with non-degeneracy conditions (numerically checked) -/
def rule74_listRule86Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r86_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:86"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15407
  description := "RUBI 7.3.1 #86"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:86" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#86"

/-- integration.rubi_7_3_1_r87 with non-degeneracy conditions (numerically checked) -/
def rule75_listRule87Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r87_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:87"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0)]
  priority := 10025
  description := "RUBI 7.3.1 #87"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:87" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#87"

/-- integration.rubi_7_3_1_r89 with non-degeneracy conditions (numerically checked) -/
def rule77_listRule89Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r89_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "m") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0)]
  priority := 10026
  description := "RUBI 7.3.1 #89"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:89" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#89"

/-- integration.rubi_7_3_4_r45 with non-degeneracy conditions (numerically checked) -/
def rule53_listRule45_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r45_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 10118
  description := "RUBI 7.3.4 #45"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:45" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#45"

/-- integration.rubi_7_3_4_r46 with non-degeneracy conditions (numerically checked) -/
def rule54_listRule46_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r46_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 15424
  description := "RUBI 7.3.4 #46"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:46" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#46"

/-- integration.rubi_7_3_4_r47 with non-degeneracy conditions (numerically checked) -/
def rule55_listRule47_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r47_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 10119
  description := "RUBI 7.3.4 #47"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:47" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#47"

/-- integration.rubi_7_3_4_r48 with non-degeneracy conditions (numerically checked) -/
def rule56_listRule48_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r48_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 15402
  description := "RUBI 7.3.4 #48"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:48" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#48"

/-- integration.rubi_7_3_4_r49 with non-degeneracy conditions (numerically checked) -/
def rule57_listRule49_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r49_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10120
  description := "RUBI 7.3.4 #49"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:49" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#49"

/-- integration.rubi_7_3_4_r50 with non-degeneracy conditions (numerically checked) -/
def rule58_listRule50_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r50_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15221
  description := "RUBI 7.3.4 #50"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:50" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#50"

/-- integration.rubi_7_3_4_r53 with non-degeneracy conditions (numerically checked) -/
def rule61_listRule53_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r53_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10121
  description := "RUBI 7.3.4 #53"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:53" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#53"

/-- integration.rubi_7_3_4_r54 with non-degeneracy conditions (numerically checked) -/
def rule62_listRule54_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r54_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15207
  description := "RUBI 7.3.4 #54"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:54" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#54"

/-- integration.rubi_7_3_4_r59 with non-degeneracy conditions (numerically checked) -/
def rule67_listRule59_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r59_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10123
  description := "RUBI 7.3.4 #59"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:59" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#59"

/-- integration.rubi_7_3_4_r60 with non-degeneracy conditions (numerically checked) -/
def rule68_listRule60_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r60_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15425
  description := "RUBI 7.3.4 #60"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:60" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#60"

/-- integration.rubi_7_3_4_r62 with non-degeneracy conditions (numerically checked) -/
def rule70_listRule62_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r62_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)]
  priority := 15403
  description := "RUBI 7.3.4 #62"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:62" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#62"

/-- integration.rubi_7_3_4_r63 with non-degeneracy conditions (numerically checked) -/
def rule71_listRule63_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r63_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10125
  description := "RUBI 7.3.4 #63"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:63" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#63"

/-- integration.rubi_7_3_4_r65 with non-degeneracy conditions (numerically checked) -/
def rule73_listRule65_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r65_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10126
  description := "RUBI 7.3.4 #65"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:65" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#65"

/-- integration.rubi_7_3_4_r66 with non-degeneracy conditions (numerically checked) -/
def rule74_listRule66_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r66_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15208
  description := "RUBI 7.3.4 #66"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:66" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#66"

/-- integration.rubi_7_3_4_r67 with non-degeneracy conditions (numerically checked) -/
def rule75_listRule67_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r67_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0)]
  priority := 10127
  description := "RUBI 7.3.4 #67"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:67" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#67"

/-- integration.rubi_7_3_4_r69 with non-degeneracy conditions (numerically checked) -/
def rule77_listRule69_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r69_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "m") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0)]
  priority := 11927
  description := "RUBI 7.3.4 #69"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:69" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#69"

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

theorem rule57_listRule69Section7_3_1_nondegenerate_real : rule57_listRule69Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule57_listRule69Section7_3_1_nondegenerate.conditions rule57_listRule69Section7_3_1_nondegenerate.body
    rule57_listRule69Section7_3_1_nondegenerate.result rule57_listRule69Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "e" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rule57_listRule69Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule57_listRule69Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule57_listRule69Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, he⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  have hcz : env "c" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  have hd : env "d" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule57_listRule69Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule57_listRule69Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule57_listRule69Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hk0 : ¬ k < 0 := by omega
    tauto
  have hlin : ∀ w, -1 < env "c" * w → env "c" * w < 1 → 1 + -(env "c" * w) ≠ 0 := by
    intro w h1 h2; linarith
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule57_listRule69Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hl := hlin w hb.2.1 hb.2.2
    simp [Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, hb.2.1, hb.2.2]
    exact ⟨fun h => absurd h (by omega), hl⟩
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule57_listRule69Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, hcz, hd, hb,
      he, hp1, hB.2.1, hB.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · simp only [rule57_listRule69Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
        (1 - env "c" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule57_listRule69Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule57_listRule69Section7_3_1_nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (k + 1) *
            (env "b" * env "e" * (env "p" + 1))⁻¹ + (env "c" * env "d")⁻¹ * Φ "I1" w := by
      funext w; simp [rule57_listRule69Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule57_listRule69Section7_3_1_nondegenerate.body =
        t * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rule57_listRule69Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    refine ((hP.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1]
    have hD := S7_3.one_sub_sq_mul_ne hc1 hc2
    have hl := hlin t hc1 hc2
    have hl' : 1 - env "c" * t ≠ 0 := by intro h; apply hl; linear_combination h
    have hl2 : 1 + env "c" * t ≠ 0 := by intro h; linarith
    have hfac : 1 - env "c" ^ 2 * t ^ 2 = (1 - env "c" * t) * (1 + env "c" * t) := by ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = P
    have hden : env "d" + env "e" * t ^ 2 = env "d" * ((1 - env "c" * t) * (1 + env "c" * t)) := by
      rw [he']; ring
    rw [hden, he', hfac]
    field_simp
    ring

theorem rule61_listRule73Section7_3_1_nondegenerate_real : rule61_listRule73Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule61_listRule73Section7_3_1_nondegenerate.conditions rule61_listRule73Section7_3_1_nondegenerate.body
    rule61_listRule73Section7_3_1_nondegenerate.result rule61_listRule73Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rule61_listRule73Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule61_listRule73Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule61_listRule73Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule61_listRule73Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule61_listRule73Section7_3_1_nondegenerate.body →
      (¬ w = 0 ∧ ¬ env "d" + env "e" * w ^ 2 = 0) ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule61_listRule73Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hk0 : ¬ k < 0 := by omega
    tauto
  have hlin : ∀ w, -1 < env "c" * w → env "c" * w < 1 → 1 + env "c" * w ≠ 0 := by
    intro w h1 h2; linarith
  obtain ⟨⟨ht0, hD0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule61_listRule73Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hl := hlin w hb.2.1 hb.2.2
    simp [Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, hb.1.1, hl, hb.2.1, hb.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule61_listRule73Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, hd, hb, hp1,
      hB.2.1, hB.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · simp only [rule61_listRule73Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
        (t * (1 + env "c" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule61_listRule73Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule61_listRule73Section7_3_1_nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (k + 1) *
            (env "b" * env "d" * (env "p" + 1))⁻¹ + (env "d")⁻¹ * Φ "I1" w := by
      funext w; simp [rule61_listRule73Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule61_listRule73Section7_3_1_nondegenerate.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          (t * (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule61_listRule73Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    refine ((hP.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1]
    have hD := S7_3.one_sub_sq_mul_ne hc1 hc2
    have hl := hlin t hc1 hc2
    have hl2 : 1 - env "c" * t ≠ 0 := by intro h; linarith
    have hfac : 1 - env "c" ^ 2 * t ^ 2 = (1 - env "c" * t) * (1 + env "c" * t) := by ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = P
    have hden : env "d" + env "e" * t ^ 2 = env "d" * ((1 - env "c" * t) * (1 + env "c" * t)) := by
      rw [he']; ring
    rw [hden, hfac]
    field_simp
    ring

theorem rule67_listRule79Section7_3_1_nondegenerate_real : rule67_listRule79Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule67_listRule79Section7_3_1_nondegenerate.conditions rule67_listRule79Section7_3_1_nondegenerate.body
    rule67_listRule79Section7_3_1_nondegenerate.result rule67_listRule79Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q")
      (.int 1))) (.int 0)) (by simp [rule67_listRule79Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule67_listRule79Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule67_listRule79Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨-, he⟩, hq1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  have hcz : env "c" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  have hd : env "d" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  rcases hkq : intValue? (env "q") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67_listRule79Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67_listRule79Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, hkp] at h
  have hq : env "q" = (j : ℝ) := (intValue?_eq _ _).1 hkq
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "q" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule67_listRule79Section7_3_1_nondegenerate.body →
      (j < 0 → env "d" + env "e" * w ^ 2 ≠ 0) ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule67_listRule79Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, hkp, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hj0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule67_listRule79Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, Interp.real, hkq, ep, Toolkit.intValue_real_two, hb.2.1, hb.2.2]
    exact ⟨hb.1, fun h => absurd h (by omega)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule67_listRule79Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hcz,
      hq1, hb.2.1, hb.2.2]
    exact ⟨fun h => hb.1 (by omega), fun h => absurd h (by omega)⟩
  · simp only [rule67_listRule79Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ j *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkq, ep, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule67_listRule79Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule67_listRule79Section7_3_1_nondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (2 * env "e" * (env "q" + 1))⁻¹ +
          env "b" * env "p" * (2 * env "c" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rule67_listRule79Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule67_listRule79Section7_3_1_nondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ j *
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k := by
      simp [rule67_listRule79Section7_3_1_nondegenerate, eval, Interp.real, hkq, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j < 0
      · exact Or.inl (hj0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hj0 h)
      · exact Or.inr (by omega)
    have hA := ((S7_3.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hPq := (hasDerivAt_zpow (j + 1) _ hz).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hPp := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hPq.mul hPp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hz0]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)) (k - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAk]
    have hj1 : ((j + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hj1, ← hp]
    have hD := S7_3.one_sub_sq_mul_ne hc1 hc2
    generalize (env "d" + env "e" * t ^ 2) ^ j = Q
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = P
    generalize Real.artanh (env "c" * t) = T
    have hden : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    rw [hden, he']
    field_simp
    ring

theorem rule57_listRule49_nondegenerate_real : rule57_listRule49_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule57_listRule49_nondegenerate.conditions rule57_listRule49_nondegenerate.body
    rule57_listRule49_nondegenerate.result rule57_listRule49_nondegenerate.integrals
  exact rule57_listRule69Section7_3_1_nondegenerate_real

theorem rule61_listRule53_nondegenerate_real : rule61_listRule53_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule61_listRule53_nondegenerate.conditions rule61_listRule53_nondegenerate.body
    rule61_listRule53_nondegenerate.result rule61_listRule53_nondegenerate.integrals
  exact rule61_listRule73Section7_3_1_nondegenerate_real

theorem rule67_listRule59_nondegenerate_real : rule67_listRule59_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule67_listRule59_nondegenerate.conditions rule67_listRule59_nondegenerate.body
    rule67_listRule59_nondegenerate.result rule67_listRule59_nondegenerate.integrals
  exact rule67_listRule79Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem inv_bounds_ne {y : ℝ} (h1 : -1 < y⁻¹) (h2 : y⁻¹ < 1) : y ≠ 1 ∧ y ≠ -1 :=
  ⟨fun h => by rw [h, inv_one] at h2; exact lt_irrefl _ h2,
   fun h => by rw [h] at h1; norm_num at h1⟩

theorem rule58_listRule70Section7_3_1_nondegenerate_real : rule58_listRule70Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule58_listRule70Section7_3_1_nondegenerate.conditions rule58_listRule70Section7_3_1_nondegenerate.body
    rule58_listRule70Section7_3_1_nondegenerate.result rule58_listRule70Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "e" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rule58_listRule70Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule58_listRule70Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule58_listRule70Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, he⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  have hcz : env "c" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  have hd : env "d" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule58_listRule70Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule58_listRule70Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule58_listRule70Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hk0 : ¬ k < 0 := by omega
    tauto
  have hlin : ∀ w, ¬ env "c" = 0 ∧ ¬ w = 0 → -1 < w⁻¹ * (env "c")⁻¹ → w⁻¹ * (env "c")⁻¹ < 1 →
      1 + -(env "c" * w) ≠ 0 := by
    intro w hcw h1 h2 h
    have hb := inv_bounds_ne (y := env "c" * w) (by rwa [mul_inv_rev]) (by rwa [mul_inv_rev])
    exact hb.1 (by linarith)
  obtain ⟨hD0, ⟨-, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule58_listRule70Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hl := hlin w hb.2.1 hb.2.2.1 hb.2.2.2
    simp [Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2]
    exact ⟨fun h => absurd h (by omega), hl⟩
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule58_listRule70Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, hcz, hd, hb,
      he, hp1, hB.2.1.2, hB.2.2.1, hB.2.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · simp only [rule58_listRule70Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k *
        (1 - env "c" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule58_listRule70Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule58_listRule70Section7_3_1_nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (k + 1) *
            (env "b" * env "e" * (env "p" + 1))⁻¹ + (env "c" * env "d")⁻¹ * Φ "I1" w := by
      funext w; simp [rule58_listRule70Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule58_listRule70Section7_3_1_nondegenerate.body =
        t * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k *
          (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rule58_listRule70Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    refine ((hP.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1]
    have hD := S7_3.one_sub_sq_inv_ne hct h1 h2
    have hl := hlin t ⟨hcz, ht0⟩ hc1 hc2
    have hl' : 1 - env "c" * t ≠ 0 := by intro h; apply hl; linear_combination h
    have hl2 : 1 + env "c" * t ≠ 0 := fun h => (inv_bounds_ne h1 h2).2 (by linarith)
    have hfac : 1 - env "c" ^ 2 * t ^ 2 = (1 - env "c" * t) * (1 + env "c" * t) := by ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k = P
    have hden : env "d" + env "e" * t ^ 2 = env "d" * ((1 - env "c" * t) * (1 + env "c" * t)) := by
      rw [he']; ring
    rw [hden, he', hfac]
    field_simp
    ring

theorem rule62_listRule74Section7_3_1_nondegenerate_real : rule62_listRule74Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule62_listRule74Section7_3_1_nondegenerate.conditions rule62_listRule74Section7_3_1_nondegenerate.body
    rule62_listRule74Section7_3_1_nondegenerate.result rule62_listRule74Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rule62_listRule74Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule62_listRule74Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule62_listRule74Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule62_listRule74Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule62_listRule74Section7_3_1_nondegenerate.body →
      (¬ w = 0 ∧ ¬ env "d" + env "e" * w ^ 2 = 0) ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule62_listRule74Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hk0 : ¬ k < 0 := by omega
    tauto
  have hlin : ∀ w, ¬ env "c" = 0 ∧ ¬ w = 0 → -1 < w⁻¹ * (env "c")⁻¹ → w⁻¹ * (env "c")⁻¹ < 1 →
      1 + env "c" * w ≠ 0 := by
    intro w hcw h1 h2 h
    have hb := inv_bounds_ne (y := env "c" * w) (by rwa [mul_inv_rev]) (by rwa [mul_inv_rev])
    exact hb.2 (by linarith)
  obtain ⟨⟨ht0, hD0⟩, ⟨hcz, -⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule62_listRule74Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hl := hlin w hb.2.1 hb.2.2.1 hb.2.2.2
    simp [Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, hb.1.1, hl, hb.2.1.1, hb.2.2.1, hb.2.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule62_listRule74Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, hd, hb, hp1,
      hB.2.1.1, hB.2.1.2, hB.2.2.1, hB.2.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · simp only [rule62_listRule74Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k *
        (t * (1 + env "c" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule62_listRule74Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule62_listRule74Section7_3_1_nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (k + 1) *
            (env "b" * env "d" * (env "p" + 1))⁻¹ + (env "d")⁻¹ * Φ "I1" w := by
      funext w; simp [rule62_listRule74Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule62_listRule74Section7_3_1_nondegenerate.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k *
          (t * (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule62_listRule74Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    refine ((hP.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1]
    have hD := S7_3.one_sub_sq_inv_ne hct h1 h2
    have hl := hlin t ⟨hcz, ht0⟩ hc1 hc2
    have hl2 : 1 - env "c" * t ≠ 0 := fun h => (inv_bounds_ne h1 h2).1 (by linarith)
    have hfac : 1 - env "c" ^ 2 * t ^ 2 = (1 - env "c" * t) * (1 + env "c" * t) := by ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k = P
    have hden : env "d" + env "e" * t ^ 2 = env "d" * ((1 - env "c" * t) * (1 + env "c" * t)) := by
      rw [he']; ring
    rw [hden, hfac]
    field_simp
    ring

theorem rule68_listRule80Section7_3_1_nondegenerate_real : rule68_listRule80Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule68_listRule80Section7_3_1_nondegenerate.conditions rule68_listRule80Section7_3_1_nondegenerate.body
    rule68_listRule80Section7_3_1_nondegenerate.result rule68_listRule80Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q")
      (.int 1))) (.int 0)) (by simp [rule68_listRule80Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule68_listRule80Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule68_listRule80Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨-, he⟩, hq1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  have hcz : env "c" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  have hd : env "d" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  rcases hkq : intValue? (env "q") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule68_listRule80Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, Toolkit.intValue_real_neg_one] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule68_listRule80Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, hkp, Toolkit.intValue_real_neg_one] at h
  have hq : env "q" = (j : ℝ) := (intValue?_eq _ _).1 hkq
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "q" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule68_listRule80Section7_3_1_nondegenerate.body →
      (j < 0 → env "d" + env "e" * w ^ 2 ≠ 0) ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule68_listRule80Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, hkp, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hj0, ⟨-, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule68_listRule80Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, Interp.real, hkq, ep, Toolkit.intValue_real_two, hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2, Toolkit.intValue_real_neg_one]
    exact ⟨hb.1, fun h => absurd h (by omega)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule68_listRule80Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hcz,
      hq1, hb.2.1.2, hb.2.2.1, hb.2.2.2]
    exact ⟨fun h => hb.1 (by omega), fun h => absurd h (by omega)⟩
  · simp only [rule68_listRule80Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ j *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkq, ep, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule68_listRule80Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule68_listRule80Section7_3_1_nondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ k * (2 * env "e" * (env "q" + 1))⁻¹ +
          env "b" * env "p" * (2 * env "c" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rule68_listRule80Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule68_listRule80Section7_3_1_nondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ j *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k := by
      simp [rule68_listRule80Section7_3_1_nondegenerate, eval, Interp.real, hkq, hkp, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j < 0
      · exact Or.inl (hj0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hj0 h)
      · exact Or.inr (by omega)
    have hA := ((S7_3.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hPq := (hasDerivAt_zpow (j + 1) _ hz).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hPp := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hPq.mul hPp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hz0]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) (k - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAk]
    have hj1 : ((j + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hj1, ← hp]
    have hD := S7_3.one_sub_sq_inv_ne hct h1 h2
    generalize (env "d" + env "e" * t ^ 2) ^ j = Q
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) = P
    generalize Real.artanh (env "c" * t)⁻¹ = T
    have hden : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    rw [hden, he']
    field_simp
    ring

theorem rule58_listRule50_nondegenerate_real : rule58_listRule50_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule58_listRule50_nondegenerate.conditions rule58_listRule50_nondegenerate.body
    rule58_listRule50_nondegenerate.result rule58_listRule50_nondegenerate.integrals
  exact rule58_listRule70Section7_3_1_nondegenerate_real

theorem rule62_listRule54_nondegenerate_real : rule62_listRule54_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule62_listRule54_nondegenerate.conditions rule62_listRule54_nondegenerate.body
    rule62_listRule54_nondegenerate.result rule62_listRule54_nondegenerate.integrals
  exact rule62_listRule74Section7_3_1_nondegenerate_real

theorem rule68_listRule60_nondegenerate_real : rule68_listRule60_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule68_listRule60_nondegenerate.conditions rule68_listRule60_nondegenerate.body
    rule68_listRule60_nondegenerate.result rule68_listRule60_nondegenerate.integrals
  exact rule68_listRule80Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem zpow_add_two_of (A : ℝ) (j : ℤ) (h : 0 ≤ j) : A ^ (j + 2) = A ^ j * A ^ 2 := by
  lift j to ℕ using h
  rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
    pow_add]

theorem rule53_listRule65Section7_3_1_nondegenerate_real : rule53_listRule65Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule53_listRule65Section7_3_1_nondegenerate.conditions rule53_listRule65Section7_3_1_nondegenerate.body
    rule53_listRule65Section7_3_1_nondegenerate.result rule53_listRule65Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule53_listRule65Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmgt : 1 < env "m" := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rule53_listRule65Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpgt : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule53_listRule65Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule53_listRule65Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule53_listRule65Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hj : 2 ≤ j := by
    have : (1 : ℝ) < j := hm ▸ hmgt
    exact_mod_cast (show (1 : ℤ) < j by exact_mod_cast this)
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hp ▸ hpgt
    exact_mod_cast this
  have em : intValue? (env "m" + -2) = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em' : intValue? (env "m" - 2) = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em'' : intValue? (-2 + env "m") = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ j < 2 := by omega
  have hj2' : ¬ j - 2 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule53_listRule65Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rule53_listRule65Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule53_listRule65Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [rule53_listRule65Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, Interp.real, hkp, em, hj2', hk0]
      tauto
    · filter_upwards [hF] with w hw
      simp [rule53_listRule65Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, Interp.real, hkp, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj2', hk0]
      tauto
  · filter_upwards with w
    simp [rule53_listRule65Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he]
  · simp only [rule53_listRule65Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hD0 := hD t hF.self_of_nhds
    set A := eval Interp.real (Function.update env "x" t)
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
        (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) with hA
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 2) * A) t := by
      convert hΦ1 using 1
      simp [hA, eval, Interp.real, em, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 2) * A *
        (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [hA, eval, Interp.real, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule53_listRule65Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule53_listRule65Section7_3_1_nondegenerate.result) =
        fun w => env "f" ^ 2 * (env "e")⁻¹ * Φ "I1" w +
          -env "d" * env "f" ^ 2 * (env "e")⁻¹ * Φ "I2" w := by
      funext w; simp [rule53_listRule65Section7_3_1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule53_listRule65Section7_3_1_nondegenerate.body =
        (env "f" * t) ^ j * A * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rule53_listRule65Section7_3_1_nondegenerate, hA, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hjj : (env "f" * t) ^ j = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 2 := by
      have := zpow_add_two_of (env "f" * t) (j - 2) (by omega)
      rwa [sub_add_cancel] at this
    rw [hjj]
    generalize (env "f" * t) ^ (j - 2) = P
    field_simp
    ring

theorem rule53_listRule45_nondegenerate_real : rule53_listRule45_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule53_listRule45_nondegenerate.conditions rule53_listRule45_nondegenerate.body
    rule53_listRule45_nondegenerate.result rule53_listRule45_nondegenerate.integrals
  exact rule53_listRule65Section7_3_1_nondegenerate_real

theorem rule55_listRule67Section7_3_1_nondegenerate_real : rule55_listRule67Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule55_listRule67Section7_3_1_nondegenerate.conditions rule55_listRule67Section7_3_1_nondegenerate.body
    rule55_listRule67Section7_3_1_nondegenerate.result rule55_listRule67Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule55_listRule67Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmlt : env "m" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule55_listRule67Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpgt : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule55_listRule67Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule55_listRule67Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule55_listRule67Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hj : j < -1 := by
    have : (j : ℝ) < -1 := hm ▸ hmlt
    exact_mod_cast this
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hp ▸ hpgt
    exact_mod_cast this
  have em : intValue? (env "m" + 2) = some (j + 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hjn : j < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule55_listRule67Section7_3_1_nondegenerate.body →
      env "f" * w ≠ 0 ∧ env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rule55_listRule67Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hjn] at h
    refine ⟨mul_ne_zero ?_ ?_, ?_⟩ <;> tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule55_listRule67Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [rule55_listRule67Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, Interp.real, hkm, hkp, hk0]
      tauto
    · filter_upwards [hF] with w hw
      simp [rule55_listRule67Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, Interp.real, hkp, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0]
      tauto
  · have hf0 : env "f" ≠ 0 := left_ne_zero_of_mul (hBody t hF.self_of_nhds).1
    filter_upwards with w
    simp [rule55_listRule67Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hd, hf0]
  · simp only [rule55_listRule67Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hft, hD0⟩ := hBody t hF.self_of_nhds
    have hf0 : env "f" ≠ 0 := left_ne_zero_of_mul hft
    have ht0 : t ≠ 0 := right_ne_zero_of_mul hft
    set A := eval Interp.real (Function.update env "x" t)
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
        (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) with hA
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ j * A) t := by
      convert hΦ1 using 1
      simp [hA, eval, Interp.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j + 2) * A *
        (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [hA, eval, Interp.real, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule55_listRule67Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule55_listRule67Section7_3_1_nondegenerate.result) =
        fun w => (env "d")⁻¹ * Φ "I1" w +
          -env "e" * (env "d" * env "f" ^ 2)⁻¹ * Φ "I2" w := by
      funext w; simp [rule55_listRule67Section7_3_1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule55_listRule67Section7_3_1_nondegenerate.body =
        (env "f" * t) ^ j * A * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rule55_listRule67Section7_3_1_nondegenerate, hA, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [zpow_add₀ hft]
    generalize (env "f" * t) ^ j = P
    field_simp
    ring

theorem rule55_listRule47_nondegenerate_real : rule55_listRule47_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule55_listRule47_nondegenerate.conditions rule55_listRule47_nondegenerate.body
    rule55_listRule47_nondegenerate.result rule55_listRule47_nondegenerate.integrals
  exact rule55_listRule67Section7_3_1_nondegenerate_real

theorem rule54_listRule66Section7_3_1_nondegenerate_real : rule54_listRule66Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule54_listRule66Section7_3_1_nondegenerate.conditions rule54_listRule66Section7_3_1_nondegenerate.body
    rule54_listRule66Section7_3_1_nondegenerate.result rule54_listRule66Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule54_listRule66Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmgt : 1 < env "m" := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rule54_listRule66Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpgt : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule54_listRule66Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule54_listRule66Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule54_listRule66Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hj : 2 ≤ j := by
    have : (1 : ℝ) < j := hm ▸ hmgt
    exact_mod_cast (show (1 : ℤ) < j by exact_mod_cast this)
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hp ▸ hpgt
    exact_mod_cast this
  have em : intValue? (env "m" + -2) = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em' : intValue? (env "m" - 2) = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em'' : intValue? (-2 + env "m") = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ j < 2 := by omega
  have hj2' : ¬ j - 2 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule54_listRule66Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rule54_listRule66Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule54_listRule66Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [rule54_listRule66Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, Interp.real, hkp, em, Toolkit.intValue_real_neg_one, hj2', hk0]
      tauto
    · filter_upwards [hF] with w hw
      simp [rule54_listRule66Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, Interp.real, hkp, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj2', hk0]
      tauto
  · filter_upwards with w
    simp [rule54_listRule66Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he]
  · simp only [rule54_listRule66Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hD0 := hD t hF.self_of_nhds
    set A := eval Interp.real (Function.update env "x" t)
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
        (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) with hA
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 2) * A) t := by
      convert hΦ1 using 1
      simp [hA, eval, Interp.real, em, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 2) * A *
        (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [hA, eval, Interp.real, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule54_listRule66Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule54_listRule66Section7_3_1_nondegenerate.result) =
        fun w => env "f" ^ 2 * (env "e")⁻¹ * Φ "I1" w +
          -env "d" * env "f" ^ 2 * (env "e")⁻¹ * Φ "I2" w := by
      funext w; simp [rule54_listRule66Section7_3_1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule54_listRule66Section7_3_1_nondegenerate.body =
        (env "f" * t) ^ j * A * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rule54_listRule66Section7_3_1_nondegenerate, hA, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hjj : (env "f" * t) ^ j = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 2 := by
      have := zpow_add_two_of (env "f" * t) (j - 2) (by omega)
      rwa [sub_add_cancel] at this
    rw [hjj]
    generalize (env "f" * t) ^ (j - 2) = P
    field_simp
    ring

theorem rule54_listRule46_nondegenerate_real : rule54_listRule46_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule54_listRule46_nondegenerate.conditions rule54_listRule46_nondegenerate.body
    rule54_listRule46_nondegenerate.result rule54_listRule46_nondegenerate.integrals
  exact rule54_listRule66Section7_3_1_nondegenerate_real

theorem rule56_listRule68Section7_3_1_nondegenerate_real : rule56_listRule68Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule56_listRule68Section7_3_1_nondegenerate.conditions rule56_listRule68Section7_3_1_nondegenerate.body
    rule56_listRule68Section7_3_1_nondegenerate.result rule56_listRule68Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule56_listRule68Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmlt : env "m" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule56_listRule68Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpgt : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule56_listRule68Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule56_listRule68Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule56_listRule68Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hj : j < -1 := by
    have : (j : ℝ) < -1 := hm ▸ hmlt
    exact_mod_cast this
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hp ▸ hpgt
    exact_mod_cast this
  have em : intValue? (env "m" + 2) = some (j + 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hjn : j < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule56_listRule68Section7_3_1_nondegenerate.body →
      env "f" * w ≠ 0 ∧ env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rule56_listRule68Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hjn] at h
    refine ⟨mul_ne_zero ?_ ?_, ?_⟩ <;> tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule56_listRule68Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [rule56_listRule68Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, hk0]
      tauto
    · filter_upwards [hF] with w hw
      simp [rule56_listRule68Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, Interp.real, hkp, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0]
      tauto
  · have hf0 : env "f" ≠ 0 := left_ne_zero_of_mul (hBody t hF.self_of_nhds).1
    filter_upwards with w
    simp [rule56_listRule68Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hd, hf0]
  · simp only [rule56_listRule68Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hft, hD0⟩ := hBody t hF.self_of_nhds
    have hf0 : env "f" ≠ 0 := left_ne_zero_of_mul hft
    have ht0 : t ≠ 0 := right_ne_zero_of_mul hft
    set A := eval Interp.real (Function.update env "x" t)
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
        (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) with hA
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ j * A) t := by
      convert hΦ1 using 1
      simp [hA, eval, Interp.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j + 2) * A *
        (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [hA, eval, Interp.real, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule56_listRule68Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule56_listRule68Section7_3_1_nondegenerate.result) =
        fun w => (env "d")⁻¹ * Φ "I1" w +
          -env "e" * (env "d" * env "f" ^ 2)⁻¹ * Φ "I2" w := by
      funext w; simp [rule56_listRule68Section7_3_1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule56_listRule68Section7_3_1_nondegenerate.body =
        (env "f" * t) ^ j * A * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rule56_listRule68Section7_3_1_nondegenerate, hA, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [zpow_add₀ hft]
    generalize (env "f" * t) ^ j = P
    field_simp
    ring

theorem rule56_listRule48_nondegenerate_real : rule56_listRule48_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule56_listRule48_nondegenerate.conditions rule56_listRule48_nondegenerate.body
    rule56_listRule48_nondegenerate.result rule56_listRule48_nondegenerate.integrals
  exact rule56_listRule68Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule73_listRule85Section7_3_1_nondegenerate_real : rule73_listRule85Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule73_listRule85Section7_3_1_nondegenerate.conditions rule73_listRule85Section7_3_1_nondegenerate.body
    rule73_listRule85Section7_3_1_nondegenerate.result rule73_listRule85Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "b" * env "c" ^ 3 * env "d" ^ 2 * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b"))
      (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1)))
      (.int 0)) (by simp [rule73_listRule85Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_three] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule73_listRule85Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule73_listRule85Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    true_and] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule73_listRule85Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have hk1'' : ¬ k - 1 < 0 := by omega
  have hkp1 : ¬ k + 1 < 0 := by omega
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep' : intValue? (env "p" - 1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep'' : intValue? (-1 + env "p") = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule73_listRule85Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule73_listRule85Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0] at h
    tauto
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule73_listRule85Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, Interp.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1'', hB.1, hB.2.1,
      hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule73_listRule85Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, hb,
      hcz, hd, hp1, hk0, hkp1, hB.1, hB.2.1, hB.2.2]
  · simp only [rule73_listRule85Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
        ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule73_listRule85Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule73_listRule85Section7_3_1_nondegenerate.result) =
        fun w => -(env "a" + env "b" * Real.artanh (env "c" * w)) ^ (k + 1) *
            (2 * env "b" * env "c" ^ 3 * env "d" ^ 2 * (env "p" + 1))⁻¹ +
          w * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k *
            (2 * env "c" ^ 2 * env "d" * (env "d" + env "e" * w ^ 2))⁻¹ +
          -env "b" * env "p" * (2 * env "c")⁻¹ * Φ "I1" w := by
      funext w; simp [rule73_listRule85Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three]
    have hEF : eval Interp.real (Function.update env "x" t) rule73_listRule85Section7_3_1_nondegenerate.body =
        t ^ 2 * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹ := by
      simp [rule73_listRule85Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hP1 := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    have hP0 := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    have hden : 2 * env "c" ^ 2 * env "d" * (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hcz, hd, hD0]
    have hQ := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (2 * env "c" ^ 2 * env "d")).inv (by simpa [mul_assoc] using hden)
    refine (((hP1.neg.mul_const _).add (((hasDerivAt_id' t).mul hP0).mul hQ)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, add_sub_cancel_right]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)) (k - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAk]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1, ← hp]
    have hD := S7_3.one_sub_sq_mul_ne hc1 hc2
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = P
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [hdenD, he']
    field_simp
    ring

theorem rule73_listRule65_nondegenerate_real : rule73_listRule65_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule73_listRule65_nondegenerate.conditions rule73_listRule65_nondegenerate.body
    rule73_listRule65_nondegenerate.result rule73_listRule65_nondegenerate.integrals
  exact rule73_listRule85Section7_3_1_nondegenerate_real

theorem rule74_listRule86Section7_3_1_nondegenerate_real : rule74_listRule86Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule74_listRule86Section7_3_1_nondegenerate.conditions rule74_listRule86Section7_3_1_nondegenerate.body
    rule74_listRule86Section7_3_1_nondegenerate.result rule74_listRule86Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "b" * env "c" ^ 3 * env "d" ^ 2 * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b"))
      (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1)))
      (.int 0)) (by simp [rule74_listRule86Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_three] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule74_listRule86Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule74_listRule86Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    true_and] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule74_listRule86Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have hk1'' : ¬ k - 1 < 0 := by omega
  have hkp1 : ¬ k + 1 < 0 := by omega
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep' : intValue? (env "p" - 1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep'' : intValue? (-1 + env "p") = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule74_listRule86Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule74_listRule86Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0] at h
    tauto
  obtain ⟨hD0, ⟨-, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule74_listRule86Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, Interp.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1'', hB.1, hB.2.1,
      hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule74_listRule86Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, hb,
      hcz, hd, hp1, hk0, hkp1, hB.1, hB.2.1.2, hB.2.2.1, hB.2.2.2]
  · simp only [rule74_listRule86Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
        ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule74_listRule86Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule74_listRule86Section7_3_1_nondegenerate.result) =
        fun w => -(env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (k + 1) *
            (2 * env "b" * env "c" ^ 3 * env "d" ^ 2 * (env "p" + 1))⁻¹ +
          w * (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ k *
            (2 * env "c" ^ 2 * env "d" * (env "d" + env "e" * w ^ 2))⁻¹ +
          -env "b" * env "p" * (2 * env "c")⁻¹ * Φ "I1" w := by
      funext w; simp [rule74_listRule86Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three]
    have hEF : eval Interp.real (Function.update env "x" t) rule74_listRule86Section7_3_1_nondegenerate.body =
        t ^ 2 * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k *
          ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹ := by
      simp [rule74_listRule86Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hP1 := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    have hP0 := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    have hden : 2 * env "c" ^ 2 * env "d" * (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hcz, hd, hD0]
    have hQ := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (2 * env "c" ^ 2 * env "d")).inv (by simpa [mul_assoc] using hden)
    refine (((hP1.neg.mul_const _).add (((hasDerivAt_id' t).mul hP0).mul hQ)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, add_sub_cancel_right]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) (k - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAk]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1, ← hp]
    have hD := S7_3.one_sub_sq_inv_ne hct h1 h2
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) = P
    generalize env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ = T
    have ht0' := ht0
    rw [hdenD, he']
    field_simp
    ring

theorem rule74_listRule66_nondegenerate_real : rule74_listRule66_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule74_listRule66_nondegenerate.conditions rule74_listRule66_nondegenerate.body
    rule74_listRule66_nondegenerate.result rule74_listRule66_nondegenerate.integrals
  exact rule74_listRule86Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule71_listRule83Section7_3_1_nondegenerate_real : rule71_listRule83Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule71_listRule83Section7_3_1_nondegenerate.conditions rule71_listRule83Section7_3_1_nondegenerate.body
    rule71_listRule83Section7_3_1_nondegenerate.result rule71_listRule83Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 4 * env "c" ^ 3 * env "d" * (env "q" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d"))
      (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)) (by simp [rule71_listRule83Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_three] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule71_listRule83Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hneg : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rule71_listRule83Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hW'
  obtain ⟨⟨⟨-, hcz⟩, hd⟩, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule71_listRule83Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have hk : k < -1 := by rw [hq] at hneg; exact_mod_cast hneg
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule71_listRule83Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule71_listRule83Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, Toolkit.intValue_real_two] at h
    have hk0 : k < 0 := by omega
    tauto
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule71_listRule83Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, Interp.real, e1, Toolkit.intValue_real_two, hb.1, hb.2.1, hb.2.2]
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule71_listRule83Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, hcz, hd, hq1,
      hb.1, hb.2.1, hb.2.2]
  · simp only [rule71_listRule83Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (k + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule71_listRule83Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule71_listRule83Section7_3_1_nondegenerate.result) =
        fun w => -env "b" * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (4 * env "c" ^ 3 * env "d" * (env "q" + 1) ^ 2)⁻¹ +
          -w * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) *
            (2 * env "c" ^ 2 * env "d" * (env "q" + 1))⁻¹ +
          (2 * env "c" ^ 2 * env "d" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rule71_listRule83Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three]
    have hEF : eval Interp.real (Function.update env "x" t) rule71_listRule83Section7_3_1_nondegenerate.body =
        t ^ 2 * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rule71_listRule83Section7_3_1_nondegenerate, eval, Interp.real, hkq, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem hc1 hc2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine ((((hP.const_mul (-env "b")).mul_const _).add (((((hasDerivAt_id' t).neg).mul hP).mul
      hA).mul_const _)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ (Or.inl hD0)]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hk1]
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
    have hD := Toolkit.one_sub_sq_ne_zero_of_mem hc1 hc2
    have hD' : 1 - env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [mul_pow] at hD
    generalize (env "d" + env "e" * t ^ 2) ^ k = P
    generalize Real.artanh (env "c" * t) = T
    rw [he]
    field_simp
    ring

theorem rule71_listRule63_nondegenerate_real : rule71_listRule63_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule71_listRule63_nondegenerate.conditions rule71_listRule63_nondegenerate.body
    rule71_listRule63_nondegenerate.result rule71_listRule63_nondegenerate.integrals
  exact rule71_listRule83Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule75_listRule87Section7_3_1_nondegenerate_real : rule75_listRule87Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule75_listRule87Section7_3_1_nondegenerate.conditions rule75_listRule87Section7_3_1_nondegenerate.body
    rule75_listRule87Section7_3_1_nondegenerate.result rule75_listRule87Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "c" * env "d" * env "m" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2)))
      (.int 0)) (by simp [rule75_listRule87Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule75_listRule87Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hmq : env "m" + 2 * env "q" + 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2))
      (.int 0)) (by simp [rule75_listRule87Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hneg : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rule75_listRule87Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    at hW'
  obtain ⟨⟨hcz, hd⟩, hm0⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule75_listRule87Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule75_listRule87Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have hk : k < -1 := by rw [hq] at hneg; exact_mod_cast hneg
  have hjk : j = -2 * k - 2 := by
    have : (j : ℝ) = -2 * k - 2 := by rw [← hm, ← hq]; linear_combination hmq
    exact_mod_cast this
  have hj : 2 ≤ j := by omega
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hj2 : ¬ j - 2 < 0 := by omega
  have hj2' : ¬ j < 2 := by omega
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have eq1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em1' : intValue? (env "m" - 1) = some (j - 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em2 : intValue? (env "m" + -2) = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em2' : intValue? (env "m" - 2) = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule75_listRule87Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule75_listRule87Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq, Toolkit.intValue_real_two, hj0, hk0] at h
    tauto
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule75_listRule87Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, Interp.real, em2, eq1, Toolkit.intValue_real_two, hj2, hB.1, hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule75_listRule87Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, em1, eq1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
      hcz, hd, hm0, hj0, hj1, hB.1, hB.2.1, hB.2.2]
  · simp only [rule75_listRule87Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 2) *
        (env "d" + env "e" * t ^ 2) ^ (k + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em2, eq1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule75_listRule87Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule75_listRule87Section7_3_1_nondegenerate.result) =
        fun w => -env "b" * (env "f" * w) ^ j * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "c" * env "d" * env "m" ^ 2)⁻¹ +
          env "f" * (env "f" * w) ^ (j - 1) * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) *
            (env "c" ^ 2 * env "d" * env "m")⁻¹ +
          -env "f" ^ 2 * (env "m" - 1) * (env "c" ^ 2 * env "d" * env "m")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule75_listRule87Section7_3_1_nondegenerate, eval, recEnv, Interp.real, hkm, em1, eq1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval Interp.real (Function.update env "x" t) rule75_listRule87Section7_3_1_nondegenerate.body =
        (env "f" * t) ^ j * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rule75_listRule87Section7_3_1_nondegenerate, eval, Interp.real, hkm, hkq, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hF0 := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hF1 := (hasDerivAt_zpow (j - 1) _ (Or.inr (by omega))).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hQ := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    refine (((((hF0.const_mul (-env "b")).mul hQ).mul_const _).add
      ((((hF1.const_mul (env "f")).mul hQ).mul hA).mul_const _)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, add_sub_cancel_right]
    have h1 : (env "f" * t) ^ (j - 1) = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 1 := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 1 (by omega)
      rwa [show j - 2 + ((1 : ℕ) : ℤ) = j - 1 by push_cast; ring] at this
    have h2 : (env "f" * t) ^ j = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 2 := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 2 (by omega)
      rwa [show j - 2 + ((2 : ℕ) : ℤ) = j by push_cast; ring] at this
    have h0 : (env "f" * t) ^ (j - 1 - 1) = (env "f" * t) ^ (j - 2) := by
      rw [show j - 1 - 1 = j - 2 by ring]
    have h3 : (env "f" * t) ^ (j - 1) = (env "f" * t) ^ (j - 2) * (env "f" * t) := by
      rw [h1, pow_one]
    rw [h0, h2, h3, zpow_add_one₀ hD0]
    have hjr : ((j : ℤ) : ℝ) = env "m" := hm.symm
    have hj1r : ((j - 1 : ℤ) : ℝ) = env "m" - 1 := by rw [hm]; push_cast; ring
    have hk1r : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hjr, hj1r, hk1r]
    have hD := S7_3.one_sub_sq_mul_ne hc1 hc2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    have hmv : env "m" = -2 * env "q" - 2 := by linear_combination hmq
    generalize (env "f" * t) ^ (j - 2) = P
    generalize (env "d" + env "e" * t ^ 2) ^ k = Q
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [hdenD, he']
    field_simp
    rw [hmv]
    ring

theorem rule75_listRule67_nondegenerate_real : rule75_listRule67_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule75_listRule67_nondegenerate.conditions rule75_listRule67_nondegenerate.body
    rule75_listRule67_nondegenerate.result rule75_listRule67_nondegenerate.integrals
  exact rule75_listRule87Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule77_listRule89Section7_3_1_nondegenerate_real : rule77_listRule89Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule77_listRule89Section7_3_1_nondegenerate.conditions rule77_listRule89Section7_3_1_nondegenerate.body
    rule77_listRule89Section7_3_1_nondegenerate.result rule77_listRule89Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "c" * env "d" * env "m" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2)))
      (.int 0)) (by simp [rule77_listRule89Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule77_listRule89Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hmq : env "m" + 2 * env "q" + 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2))
      (.int 0)) (by simp [rule77_listRule89Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hneg : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rule77_listRule89Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpgt : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule77_listRule89Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    at hW'
  obtain ⟨⟨hcz, hd⟩, hm0⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule77_listRule89Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule77_listRule89Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule77_listRule89Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkp] at h
  have hp : env "p" = (l : ℝ) := (intValue?_eq _ _).1 hkp
  have hl : 2 ≤ l := by
    have : (1 : ℝ) < l := hp ▸ hpgt
    exact_mod_cast (show (1 : ℤ) < l by exact_mod_cast this)
  have hl0 : ¬ l < 0 := by omega
  have hl1 : ¬ l - 1 < 0 := by omega
  have hl1' : ¬ l < 1 := by omega
  have hl2 : ¬ l - 2 < 0 := by omega
  have hl2' : ¬ l < 2 := by omega
  have ep1 : intValue? (env "p" + -1) = some (l - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep2 : intValue? (env "p" + -2) = some (l - 2) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have hk : k < -1 := by rw [hq] at hneg; exact_mod_cast hneg
  have hjk : j = -2 * k - 2 := by
    have : (j : ℝ) = -2 * k - 2 := by rw [← hm, ← hq]; linear_combination hmq
    exact_mod_cast this
  have hj : 2 ≤ j := by omega
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hj2 : ¬ j - 2 < 0 := by omega
  have hj2' : ¬ j < 2 := by omega
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have eq1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em1' : intValue? (env "m" - 1) = some (j - 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em2 : intValue? (env "m" + -2) = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have em2' : intValue? (env "m" - 2) = some (j - 2) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule77_listRule89Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule77_listRule89Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkp, Toolkit.intValue_real_two, hj0, hk0, hl0] at h
    tauto
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule77_listRule89Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, Interp.real, hkm, hkq, ep2, Toolkit.intValue_real_two, hj0, hl2, hB.1, hB.2.1,
        hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, Interp.real, em2, eq1, hkp, Toolkit.intValue_real_two, hj2, hl0, hB.1,
        hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule77_listRule89Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, hkp, em1, eq1, ep1,
      Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz, hd, hm0, hj0, hj1, hl0, hl1, hB.1, hB.2.1, hB.2.2]
  · simp only [rule77_listRule89Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ j * (env "d" + env "e" * t ^ 2) ^ k *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, ep2, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 2) *
        (env "d" + env "e" * t ^ 2) ^ (k + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, em2, eq1, hkp, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule77_listRule89Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule77_listRule89Section7_3_1_nondegenerate.result) =
        fun w => -env "b" * env "p" * (env "f" * w) ^ j * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (l - 1) *
            (env "c" * env "d" * env "m" ^ 2)⁻¹ +
          env "f" * (env "f" * w) ^ (j - 1) * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) ^ l *
            (env "c" ^ 2 * env "d" * env "m")⁻¹ +
          env "b" ^ 2 * env "p" * (env "p" - 1) * (env "m" ^ 2)⁻¹ * Φ "I1" w +
          -env "f" ^ 2 * (env "m" - 1) * (env "c" ^ 2 * env "d" * env "m")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule77_listRule89Section7_3_1_nondegenerate, eval, recEnv, Interp.real, hkm, hkp, em1, eq1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval Interp.real (Function.update env "x" t) rule77_listRule89Section7_3_1_nondegenerate.body =
        (env "f" * t) ^ j * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l := by
      simp [rule77_listRule89Section7_3_1_nondegenerate, eval, Interp.real, hkm, hkq, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hF0 := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hF1 := (hasDerivAt_zpow (j - 1) _ (Or.inr (by omega))).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hQ := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hP1 := (hasDerivAt_zpow (l - 1) _ (Or.inr (by omega))).comp t hA
    have hP := (hasDerivAt_zpow l _ (Or.inr (by omega))).comp t hA
    refine ((((((hF0.const_mul (-env "b" * env "p")).mul hQ).mul hP1).mul_const _).add
      ((((hF1.const_mul (env "f")).mul hQ).mul hP).mul_const _)).add
      (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, add_sub_cancel_right]
    have f2 : (env "f" * t) ^ j = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 2 := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 2 (by omega)
      rwa [show j - 2 + ((2 : ℕ) : ℤ) = j by push_cast; ring] at this
    have f1 : (env "f" * t) ^ (j - 1) = (env "f" * t) ^ (j - 2) * (env "f" * t) := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 1 (by omega)
      rwa [show j - 2 + ((1 : ℕ) : ℤ) = j - 1 by push_cast; ring, pow_one] at this
    have f0 : (env "f" * t) ^ (j - 1 - 1) = (env "f" * t) ^ (j - 2) := by
      rw [show j - 1 - 1 = j - 2 by ring]
    have g2 : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ 2 := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (l - 2) 2 (by omega)
      rwa [show l - 2 + ((2 : ℕ) : ℤ) = l by push_cast; ring] at this
    have g1 : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (l - 2) 1 (by omega)
      rwa [show l - 2 + ((1 : ℕ) : ℤ) = l - 1 by push_cast; ring, pow_one] at this
    have g0 : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 1 - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) := by
      rw [show l - 1 - 1 = l - 2 by ring]
    rw [f0, f2, f1, g0, g2, g1, zpow_add_one₀ hD0]
    have hjr : ((j : ℤ) : ℝ) = env "m" := hm.symm
    have hj1r : ((j - 1 : ℤ) : ℝ) = env "m" - 1 := by rw [hm]; push_cast; ring
    have hk1r : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    have hlr : ((l : ℤ) : ℝ) = env "p" := hp.symm
    have hl1r : ((l - 1 : ℤ) : ℝ) = env "p" - 1 := by rw [hp]; push_cast; ring
    rw [hjr, hj1r, hk1r, hlr, hl1r]
    have hD := S7_3.one_sub_sq_mul_ne hc1 hc2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    have hmv : env "m" = -2 * env "q" - 2 := by linear_combination hmq
    generalize (env "f" * t) ^ (j - 2) = P
    generalize (env "d" + env "e" * t ^ 2) ^ k = Q
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [hdenD, he']
    field_simp
    rw [hmv]
    ring

theorem rule77_listRule69_nondegenerate_real : rule77_listRule69_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule77_listRule69_nondegenerate.conditions rule77_listRule69_nondegenerate.body
    rule77_listRule69_nondegenerate.result rule77_listRule69_nondegenerate.integrals
  exact rule77_listRule89Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule70_listRule82Section7_3_1_nondegenerate_real : rule70_listRule82Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule70_listRule82Section7_3_1_nondegenerate.conditions rule70_listRule82Section7_3_1_nondegenerate.body
    rule70_listRule82Section7_3_1_nondegenerate.result rule70_listRule82Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" ^ 2 * (env "p" + 1) * (env "p" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p")
      (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)) (by simp [rule70_listRule82Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule70_listRule82Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpneg : env "p" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rule70_listRule82Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    at hW'
  obtain ⟨⟨hb, hp1⟩, hp2⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule70_listRule82Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (l : ℝ) := (intValue?_eq _ _).1 hkp
  have hl : l < -1 := by rw [hp] at hpneg; exact_mod_cast hpneg
  have hl0 : l < 0 := by omega
  have ep1 : intValue? (env "p" + 1) = some (l + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep2 : intValue? (env "p" + 2) = some (l + 2) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule70_listRule82Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧
        env "a" + env "b" * Real.artanh (w⁻¹ * (env "c")⁻¹) ≠ 0 ∧
        (¬ env "c" = 0 ∧ ¬ w = 0) ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule70_listRule82Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hl0] at h
    tauto
  obtain ⟨hD0, hA0, ⟨hcz, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hd : env "d" ≠ 0 := by
    intro h; apply hD0; rw [he', h]; ring
  have he : env "e" ≠ 0 := by rw [he']; simp [hcz, hd]
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  have hA0' : env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ ≠ 0 := by rw [mul_inv_rev]; exact hA0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule70_listRule82Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, Interp.real, ep2, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hB.1, hB.2.1, hB.2.2.1.1, hB.2.2.1.2,
      hB.2.2.2.1, hB.2.2.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule70_listRule82Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, ep1, ep2, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz,
      hd, he, hp1, hp2, hB.1, hB.2.1, hB.2.2.1.2, hB.2.2.2.1, hB.2.2.2.2]
  · simp only [rule70_listRule82Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 2) *
        ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, ep2, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule70_listRule82Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule70_listRule82Section7_3_1_nondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (l + 1) *
            (env "b" * env "c" * env "d" * (env "p" + 1) * (env "d" + env "e" * w ^ 2))⁻¹ +
          (1 + env "c" ^ 2 * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (l + 2) *
            (env "b" ^ 2 * env "e" * (env "p" + 1) * (env "p" + 2) *
              (env "d" + env "e" * w ^ 2))⁻¹ +
          4 * (env "b" ^ 2 * (env "p" + 1) * (env "p" + 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule70_listRule82Section7_3_1_nondegenerate, eval, recEnv, Interp.real, ep1, ep2, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule70_listRule82Section7_3_1_nondegenerate.body =
        t * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l *
          ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹ := by
      simp [rule70_listRule82Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hP1 := (hasDerivAt_zpow (l + 1) _ (Or.inl hA0')).comp t hA
    have hP2 := (hasDerivAt_zpow (l + 2) _ (Or.inl hA0')).comp t hA
    have hk1 : env "b" * env "c" * env "d" * (env "p" + 1) * (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hb, hcz, hd, hp1, hD0]
    have hk2 : env "b" ^ 2 * env "e" * (env "p" + 1) * (env "p" + 2) *
        (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hb, he, hp1, hp2, hD0]
    have hI1 := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (env "b" * env "c" * env "d" * (env "p" + 1))).inv (by simpa [mul_assoc] using hk1)
    have hI2 := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (env "b" ^ 2 * env "e" * (env "p" + 1) * (env "p" + 2))).inv (by simpa [mul_assoc] using hk2)
    refine (((((hasDerivAt_id' t).mul hP1).mul hI1).add
      (((Toolkit.hasDerivAt_real_even_quadratic 1 (env "c" ^ 2) t).mul hP2).mul hI2)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, add_sub_cancel_right]
    have a1 : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := zpow_add_one₀ hA0' l
    have a2 : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 2) =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ 2 := by
      rw [zpow_add₀ hA0']; norm_cast
    have a3 : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 2 - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      rw [show l + 2 - 1 = l + 1 by ring, a1]
    rw [a3, a2, a1]
    have hl1r : ((l + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    have hl2r : ((l + 2 : ℤ) : ℝ) = env "p" + 2 := by rw [hp]; push_cast; ring
    rw [hl1r, hl2r]
    have hD := S7_3.one_sub_sq_inv_ne hct h1 h2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ = T
    rw [hdenD, he']
    field_simp
    ring

theorem rule70_listRule62_nondegenerate_real : rule70_listRule62_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule70_listRule62_nondegenerate.conditions rule70_listRule62_nondegenerate.body
    rule70_listRule62_nondegenerate.result rule70_listRule62_nondegenerate.integrals
  exact rule70_listRule82Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #73: rewriting as another integral. -/
theorem rubi731r73Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule61_listRule73Section7_3_1_nondegenerate.conditions
      rule61_listRule73Section7_3_1_nondegenerate.body rule61_listRule73Section7_3_1_nondegenerate.result
      rule61_listRule73Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule61_listRule73Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬1 + c * x = 0 ∨ P.powDefined (x * (1 + c * x)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p * (a + b * I.fn Op1.arctanh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbai hd1 h1 hp1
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
  subst hw1 hz2
  grind

theorem rule61_listRule73Section7_3_1_nondegenerate_fractional_real : rule61_listRule73Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r73Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule61_listRule73Section7_3_1_nondegenerate_fractional_complex : rule61_listRule73Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r73Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #79: lowering `p` by 1. -/
theorem rubi731r79Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule67_listRule79Section7_3_1_nondegenerate.conditions
      rule67_listRule79Section7_3_1_nondegenerate.body rule67_listRule79Section7_3_1_nondegenerate.result
      rule67_listRule79Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule67_listRule79Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule67_listRule79Section7_3_1_nondegenerate_fractional_real : rule67_listRule79Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r79Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule67_listRule79Section7_3_1_nondegenerate_fractional_complex : rule67_listRule79Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r79Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #74: rewriting as another integral. -/
theorem rubi731r74Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule62_listRule74Section7_3_1_nondegenerate.conditions
      rule62_listRule74Section7_3_1_nondegenerate.body rule62_listRule74Section7_3_1_nondegenerate.result
      rule62_listRule74Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule62_listRule74Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬1 + c * x = 0 ∨ P.powDefined (x * (1 + c * x)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹))
    hd1.self_of_nhds (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 hp1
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
  subst hw1 hz5
  grind

theorem rule62_listRule74Section7_3_1_nondegenerate_fractional_real : rule62_listRule74Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r74Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule62_listRule74Section7_3_1_nondegenerate_fractional_complex : rule62_listRule74Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r74Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #80: lowering `p` by 1. -/
theorem rubi731r80Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule68_listRule80Section7_3_1_nondegenerate.conditions
      rule68_listRule80Section7_3_1_nondegenerate.body rule68_listRule80Section7_3_1_nondegenerate.result
      rule68_listRule80Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule68_listRule80Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbd.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rule68_listRule80Section7_3_1_nondegenerate_fractional_real : rule68_listRule80Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r80Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule68_listRule80Section7_3_1_nondegenerate_fractional_complex : rule68_listRule80Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r80Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.1 #65: splitting into two integrals. -/
theorem rubi731r65Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule53_listRule65Section7_3_1_nondegenerate.conditions
      rule53_listRule65Section7_3_1_nondegenerate.body rule53_listRule65Section7_3_1_nondegenerate.result
      rule53_listRule65Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule53_listRule65Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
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
  generalize hz4 : d + e * t ^ 2 = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rule53_listRule65Section7_3_1_nondegenerate_fractional_real : rule53_listRule65Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r65Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule53_listRule65Section7_3_1_nondegenerate_fractional_complex : rule53_listRule65Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r65Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.1 #67: splitting into two integrals. -/
theorem rubi731r67Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule55_listRule67Section7_3_1_nondegenerate.conditions
      rule55_listRule67Section7_3_1_nondegenerate.body rule55_listRule67Section7_3_1_nondegenerate.result
      rule55_listRule67Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule55_listRule67Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 2) = W2 at *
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
  generalize hz4 : d + e * t ^ 2 = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rule55_listRule67Section7_3_1_nondegenerate_fractional_real : rule55_listRule67Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r67Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule55_listRule67Section7_3_1_nondegenerate_fractional_complex : rule55_listRule67Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r67Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.3.1 #66: splitting into two integrals. -/
theorem rubi731r66Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule54_listRule66Section7_3_1_nondegenerate.conditions
      rule54_listRule66Section7_3_1_nondegenerate.body rule54_listRule66Section7_3_1_nondegenerate.result
      rule54_listRule66Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule54_listRule66Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbci hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hz7 : d + e * t ^ 2 = z7 at *
  field_simp
  subst hz6 hz7
  grind

theorem rule54_listRule66Section7_3_1_nondegenerate_fractional_real : rule54_listRule66Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r66Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule54_listRule66Section7_3_1_nondegenerate_fractional_complex : rule54_listRule66Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r66Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.1 #68: splitting into two integrals. -/
theorem rubi731r68Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule56_listRule68Section7_3_1_nondegenerate.conditions
      rule56_listRule68Section7_3_1_nondegenerate.body rule56_listRule68Section7_3_1_nondegenerate.result
      rule56_listRule68Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule56_listRule68Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbci hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + 2) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hz7 : d + e * t ^ 2 = z7 at *
  field_simp
  subst hz6 hz7
  grind

theorem rule56_listRule68Section7_3_1_nondegenerate_fractional_real : rule56_listRule68Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r68Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule56_listRule68Section7_3_1_nondegenerate_fractional_complex : rule56_listRule68Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r68Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.1 #85: lowering `p` by 1. -/
theorem rubi731r85Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule73_listRule85Section7_3_1_nondegenerate.conditions
      rule73_listRule85Section7_3_1_nondegenerate.body rule73_listRule85Section7_3_1_nondegenerate.result
      rule73_listRule85Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule73_listRule85Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c ^ 2 = 0 ∧ ¬d = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * c ^ 2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    have hbc1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd2.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add
    (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh
    (c * v)) hbb.self_of_nhds (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p * (a + b * I.fn Op1.arctanh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbai hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W3 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule73_listRule85Section7_3_1_nondegenerate_fractional_real : rule73_listRule85Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r85Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule73_listRule85Section7_3_1_nondegenerate_fractional_complex : rule73_listRule85Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r85Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #86: lowering `p` by 1. -/
theorem rubi731r86Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule74_listRule86Section7_3_1_nondegenerate.conditions
      rule74_listRule86Section7_3_1_nondegenerate.body rule74_listRule86Section7_3_1_nondegenerate.result
      rule74_listRule86Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule74_listRule86Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c ^ 2 = 0 ∧ ¬d = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * c ^ 2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹))
    hd2.self_of_nhds (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg).fun_add (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W3 at *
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
  subst hw1 hz5
  grind

theorem rule74_listRule86Section7_3_1_nondegenerate_fractional_real : rule74_listRule86Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r86Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule74_listRule86Section7_3_1_nondegenerate_fractional_complex : rule74_listRule86Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r86Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #83: raising `q` by 1. -/
theorem rubi731r83Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule71_listRule83Section7_3_1_nondegenerate.conditions
      rule71_listRule83Section7_3_1_nondegenerate.body rule71_listRule83Section7_3_1_nondegenerate.result
      rule71_listRule83Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule71_listRule83Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬q + 1 = 0 := by grind
  have hg3 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule71_listRule83Section7_3_1_nondegenerate_fractional_real : rule71_listRule83Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r83Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule71_listRule83Section7_3_1_nondegenerate_fractional_complex : rule71_listRule83Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r83Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.1 #87: lowering `m` by 2 and raising `q` by 1. -/
theorem rubi731r87Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule75_listRule87Section7_3_1_nondegenerate.conditions
      rule75_listRule87Section7_3_1_nondegenerate.body rule75_listRule87Section7_3_1_nondegenerate.result
      rule75_listRule87Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule75_listRule87Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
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
  field_simp
  grind

theorem rule75_listRule87Section7_3_1_nondegenerate_fractional_real : rule75_listRule87Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r87Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule75_listRule87Section7_3_1_nondegenerate_fractional_complex : rule75_listRule87Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r87Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.1 #89: splitting into two integrals. -/
theorem rubi731r89Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule77_listRule89Section7_3_1_nondegenerate.conditions
      rule77_listRule89Section7_3_1_nondegenerate.body rule77_listRule89Section7_3_1_nondegenerate.result
      rule77_listRule89Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule77_listRule89Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, hl1, hl2, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((((K.hasDerivAt_comp' (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd4.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => f * v) hd5.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbd.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 2 := by
    rw [K.pow_shift hbd0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp5 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize P.pow (f * t) (m + (-2)) = W7 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W8 at *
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
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rule77_listRule89Section7_3_1_nondegenerate_fractional_real : rule77_listRule89Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r89Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule77_listRule89Section7_3_1_nondegenerate_fractional_complex : rule77_listRule89Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r89Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.1 #82: raising `p` by 2. -/
theorem rubi731r82Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule70_listRule82Section7_3_1_nondegenerate.conditions
      rule70_listRule82Section7_3_1_nondegenerate.body rule70_listRule82Section7_3_1_nondegenerate.result
      rule70_listRule82Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule70_listRule82Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (((¬b = 0 ∧ ¬c = 0) ∧ ¬d = 0) ∧ ¬p + 1 = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^
    2 = 0 ∨ P.powDefined (b * c * d * (p + 1) * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (((¬b ^ 2 = 0 ∧ ¬(-(c ^ 2 * d)) = 0) ∧ ¬p + 1 = 0) ∧ ¬p + 2 = 0) ∧ ¬d +
    (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined (b ^ 2 * (-(c ^ 2 * d)) * (p + 1) * (p + 2) *
    (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hd2.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hd1.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 2) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 2) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz5
  grind

theorem rule70_listRule82Section7_3_1_nondegenerate_fractional_real : rule70_listRule82Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r82Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule70_listRule82Section7_3_1_nondegenerate_fractional_complex : rule70_listRule82Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r82Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

end OSR.Rubi.S7_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1, OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1, OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_real : OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1, OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1, OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1, OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_real : OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1, OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1, OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1, OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_real : OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1, OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1, OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1, OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_real : OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1, OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1_real : OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1, OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1])
      have h2 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1_real : OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1, OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1])
      have h2 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1, OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1, OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_real : OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1, OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1, OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1, OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_real : OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1, OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1, OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1, OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_real : OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1, OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1, OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1, OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_real : OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1, OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1, OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1, OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_real : OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1, OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1, OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1, OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_real : OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1, OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1, OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1, OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_real : OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1, OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1, OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1, OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_real : OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1, OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1, OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1, OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_real : OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1, OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1, OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1, OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_real : OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1, OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule53_listRule45_fractional_complex : OSR.Rubi.S7_3_4.rule53_listRule45.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule53_listRule45, OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule53_listRule45_fractional_real : OSR.Rubi.S7_3_4.rule53_listRule45.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule53_listRule45, OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule53_listRule45_real : OSR.Rubi.S7_3_4.rule53_listRule45.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule53_listRule45, OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule53_listRule65Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule54_listRule46_fractional_complex : OSR.Rubi.S7_3_4.rule54_listRule46.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule54_listRule46, OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule54_listRule46_fractional_real : OSR.Rubi.S7_3_4.rule54_listRule46.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule54_listRule46, OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule54_listRule46_real : OSR.Rubi.S7_3_4.rule54_listRule46.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule54_listRule46, OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule54_listRule66Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule55_listRule47_fractional_complex : OSR.Rubi.S7_3_4.rule55_listRule47.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule55_listRule47, OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule55_listRule47_fractional_real : OSR.Rubi.S7_3_4.rule55_listRule47.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule55_listRule47, OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule55_listRule47_real : OSR.Rubi.S7_3_4.rule55_listRule47.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule55_listRule47, OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule55_listRule67Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule56_listRule48_fractional_complex : OSR.Rubi.S7_3_4.rule56_listRule48.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule56_listRule48, OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule56_listRule48_fractional_real : OSR.Rubi.S7_3_4.rule56_listRule48.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule56_listRule48, OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule56_listRule48_real : OSR.Rubi.S7_3_4.rule56_listRule48.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule56_listRule48, OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule56_listRule68Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule57_listRule49_real : OSR.Rubi.S7_3_4.rule57_listRule49.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule57_listRule49, OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule57_listRule49])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule57_listRule49])
      have h2 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule57_listRule49])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule57_listRule49])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule57_listRule49])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule57_listRule69Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule58_listRule50_real : OSR.Rubi.S7_3_4.rule58_listRule50.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule58_listRule50, OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule58_listRule50])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule58_listRule50])
      have h2 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule58_listRule50])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule58_listRule50])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule58_listRule50])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule58_listRule70Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule61_listRule53_fractional_complex : OSR.Rubi.S7_3_4.rule61_listRule53.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule61_listRule53, OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule61_listRule53_fractional_real : OSR.Rubi.S7_3_4.rule61_listRule53.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule61_listRule53, OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule61_listRule53_real : OSR.Rubi.S7_3_4.rule61_listRule53.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule61_listRule53, OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule61_listRule53])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule61_listRule73Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule62_listRule54_fractional_complex : OSR.Rubi.S7_3_4.rule62_listRule54.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule62_listRule54, OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule62_listRule54_fractional_real : OSR.Rubi.S7_3_4.rule62_listRule54.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule62_listRule54, OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule62_listRule54_real : OSR.Rubi.S7_3_4.rule62_listRule54.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule62_listRule54, OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule62_listRule54])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule62_listRule74Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule67_listRule59_fractional_complex : OSR.Rubi.S7_3_4.rule67_listRule59.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule67_listRule59, OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule67_listRule59_fractional_real : OSR.Rubi.S7_3_4.rule67_listRule59.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule67_listRule59, OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule67_listRule59_real : OSR.Rubi.S7_3_4.rule67_listRule59.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule67_listRule59, OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule67_listRule59])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule67_listRule79Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule68_listRule60_fractional_complex : OSR.Rubi.S7_3_4.rule68_listRule60.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule68_listRule60, OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule68_listRule60_fractional_real : OSR.Rubi.S7_3_4.rule68_listRule60.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule68_listRule60, OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule68_listRule60_real : OSR.Rubi.S7_3_4.rule68_listRule60.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule68_listRule60, OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule68_listRule60])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule68_listRule80Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule70_listRule62_fractional_complex : OSR.Rubi.S7_3_4.rule70_listRule62.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule70_listRule62, OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule70_listRule62])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [OSR.Rubi.S7_3_4.rule70_listRule62])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule70_listRule62])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule70_listRule62_fractional_real : OSR.Rubi.S7_3_4.rule70_listRule62.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule70_listRule62, OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule70_listRule62])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [OSR.Rubi.S7_3_4.rule70_listRule62])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule70_listRule62])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule70_listRule62_real : OSR.Rubi.S7_3_4.rule70_listRule62.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule70_listRule62, OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule70_listRule62])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [OSR.Rubi.S7_3_4.rule70_listRule62])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule70_listRule62])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule70_listRule82Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule71_listRule63_fractional_complex : OSR.Rubi.S7_3_4.rule71_listRule63.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule71_listRule63, OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule71_listRule63_fractional_real : OSR.Rubi.S7_3_4.rule71_listRule63.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule71_listRule63, OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule71_listRule63_real : OSR.Rubi.S7_3_4.rule71_listRule63.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule71_listRule63, OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule71_listRule63])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule71_listRule83Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule73_listRule65_fractional_complex : OSR.Rubi.S7_3_4.rule73_listRule65.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule73_listRule65, OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule73_listRule65_fractional_real : OSR.Rubi.S7_3_4.rule73_listRule65.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule73_listRule65, OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule73_listRule65_real : OSR.Rubi.S7_3_4.rule73_listRule65.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule73_listRule65, OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule73_listRule65])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule73_listRule85Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule74_listRule66_fractional_complex : OSR.Rubi.S7_3_4.rule74_listRule66.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule74_listRule66, OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule74_listRule66_fractional_real : OSR.Rubi.S7_3_4.rule74_listRule66.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule74_listRule66, OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule74_listRule66_real : OSR.Rubi.S7_3_4.rule74_listRule66.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule74_listRule66, OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule74_listRule66])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule74_listRule86Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule75_listRule67_fractional_complex : OSR.Rubi.S7_3_4.rule75_listRule67.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule75_listRule67, OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule75_listRule67_fractional_real : OSR.Rubi.S7_3_4.rule75_listRule67.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule75_listRule67, OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule75_listRule67_real : OSR.Rubi.S7_3_4.rule75_listRule67.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule75_listRule67, OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule75_listRule67])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule75_listRule87Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule77_listRule69_fractional_complex : OSR.Rubi.S7_3_4.rule77_listRule69.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule77_listRule69, OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule77_listRule69_fractional_real : OSR.Rubi.S7_3_4.rule77_listRule69.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule77_listRule69, OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule77_listRule69_real : OSR.Rubi.S7_3_4.rule77_listRule69.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule77_listRule69, OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule77_listRule69])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule77_listRule89Section7_3_1_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule65_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule65.conditions rule65.body rule65.result rule65.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule65, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨H7, hp1.1, H8⟩, ?_⟩
  ring

theorem rule65_fractional_real : rule65.HoldsF .real := rule65_linear Laws.real

theorem rule65_fractional_complex : rule65.HoldsF .complex := rule65_linear Laws.complex

theorem rule66_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule66, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H8⟩, hp1.1, H9⟩, ?_⟩
  ring

theorem rule66_fractional_real : rule66.HoldsF .real := rule66_linear Laws.real

theorem rule66_fractional_complex : rule66.HoldsF .complex := rule66_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule59_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals := by
  refine L.reduction (derivative% rule59) rfl (by decide) fun env hc x hF => ?_
  simp only [rule59, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H5)) (hn1)
  refine ⟨⟨H7, hp1.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FnDeriv.arctanh ic H7 rfl⟩, ?_⟩
  have hn3 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(c * x) - 1) * h)
  have hn4 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(c * x) + 1) * h)
  have hn5 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hn6 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(c ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule59_fractional_real : rule59.HoldsF .real := rule59_reduction Laws.real .real

theorem rule59_fractional_complex : rule59.HoldsF .complex := rule59_reduction Laws.complex .complex

theorem rule63_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  refine L.reduction (derivative% rule63) rfl (by decide) fun env hc x hF => ?_
  simp only [rule63, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FnDeriv.arctanh ic H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(c ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule63_fractional_real : rule63.HoldsF .real := rule63_reduction Laws.real .real .real

theorem rule63_fractional_complex : rule63.HoldsF .complex :=
    rule63_reduction Laws.complex .complex .complex

theorem rule63_listRule75Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule63_listRule75Section7_3_1.conditions
        rule63_listRule75Section7_3_1.body rule63_listRule75Section7_3_1.result
        rule63_listRule75Section7_3_1.integrals := by
  refine L.reduction (derivative% rule63_listRule75Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule63_listRule75Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FnDeriv.arctanh ic H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(c ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule63_listRule75Section7_3_1_fractional_real : rule63_listRule75Section7_3_1.HoldsF .real
    := rule63_listRule75Section7_3_1_reduction Laws.real .real .real

theorem rule63_listRule75Section7_3_1_fractional_complex : rule63_listRule75Section7_3_1.HoldsF
    .complex := rule63_listRule75Section7_3_1_reduction Laws.complex .complex .complex

theorem rule63_listRule55_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule63_listRule55.conditions rule63_listRule55.body
        rule63_listRule55.result rule63_listRule55.integrals := by
  refine L.reduction (derivative% rule63_listRule55) rfl (by decide) fun env hc x hF => ?_
  simp only [rule63_listRule55, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FnDeriv.arctanh ic H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(c ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule63_listRule55_fractional_real : rule63_listRule55.HoldsF .real :=
    rule63_listRule55_reduction Laws.real .real .real

theorem rule63_listRule55_fractional_complex : rule63_listRule55.HoldsF .complex :=
    rule63_listRule55_reduction Laws.complex .complex .complex

theorem rule64_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals := by
  refine L.reduction (derivative% rule64) rfl (by decide) fun env hc x hF => ?_
  simp only [rule64, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, ⟨H8, H9⟩, hp1.1⟩, ⟨⟨⟨⟨H7, ⟨H8, H9⟩, hp1.1⟩, hn2⟩, hn2⟩,
      fun _ => FnDeriv.arctanh ic H9 rfl⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (mul_ne_zero (pow_ne_zero _ H4) (pow_ne_zero _ hn3))
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(c ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule64_fractional_real : rule64.HoldsF .real := rule64_reduction Laws.real .real .real

theorem rule64_fractional_complex : rule64.HoldsF .complex :=
    rule64_reduction Laws.complex .complex .complex

theorem rule69_listRule81Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule69_listRule81Section7_3_1.conditions
        rule69_listRule81Section7_3_1.body rule69_listRule81Section7_3_1.result
        rule69_listRule81Section7_3_1.integrals := by
  refine L.reduction (derivative% rule69_listRule81Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule69_listRule81Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 2) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 2 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(c * x) - 1) * h)
  have hn3 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(c * x) + 1) * h)
  have hn4 : b * c * d * (p + 1) * (d + (-(c ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b * c * d * (p + 1) * (d + (-(c ^ 2 * d)) * x ^ 2) = (-1) * (p + 1) * b * c * d ^ 2
        * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn1)) (H2)) (H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn5 : p + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : b ^ 2 * (-(c ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(c ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b ^ 2 * (-(c ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(c ^ 2 * d)) * x ^ 2) = (p + 1)
        * (p + 2) * b ^ 2 * c ^ 2 * d ^ 2 * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn5))
        (pow_ne_zero _ H2)) (pow_ne_zero _ H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn7 : b ^ 2 * (p + 1) * (p + 2) ≠ 0 := by
    rw [show b ^ 2 * (p + 1) * (p + 2) = (p + 1) * (p + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn5)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H6, hp2.1⟩, H8⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn4⟩, ⟨H6, hp2.1⟩, hn6⟩, hn7⟩,
      fun _ => FnDeriv.arctanh ic H6 rfl, fun _ => FnDeriv.arctanh ic H6 rfl⟩, ?_⟩
  have hn8 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn9 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn10 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)) (hn3)
  have hn11 : p + 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(c ^ 2 * d)) * x ^ 2 = D3 at *
  generalize eD4 : p + 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule69_listRule81Section7_3_1_fractional_real : rule69_listRule81Section7_3_1.HoldsF .real
    := rule69_listRule81Section7_3_1_reduction Laws.real .real .real

theorem rule69_listRule81Section7_3_1_fractional_complex : rule69_listRule81Section7_3_1.HoldsF
    .complex := rule69_listRule81Section7_3_1_reduction Laws.complex .complex .complex

theorem rule69_listRule61_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule69_listRule61.conditions rule69_listRule61.body
        rule69_listRule61.result rule69_listRule61.integrals := by
  refine L.reduction (derivative% rule69_listRule61) rfl (by decide) fun env hc x hF => ?_
  simp only [rule69_listRule61, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 2) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 2 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(c * x) - 1) * h)
  have hn3 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(c * x) + 1) * h)
  have hn4 : b * c * d * (p + 1) * (d + (-(c ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b * c * d * (p + 1) * (d + (-(c ^ 2 * d)) * x ^ 2) = (-1) * (p + 1) * b * c * d ^ 2
        * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn1)) (H2)) (H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn5 : p + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : b ^ 2 * (-(c ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(c ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b ^ 2 * (-(c ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(c ^ 2 * d)) * x ^ 2) = (p + 1)
        * (p + 2) * b ^ 2 * c ^ 2 * d ^ 2 * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn5))
        (pow_ne_zero _ H2)) (pow_ne_zero _ H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn7 : b ^ 2 * (p + 1) * (p + 2) ≠ 0 := by
    rw [show b ^ 2 * (p + 1) * (p + 2) = (p + 1) * (p + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn5)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H6, hp2.1⟩, H8⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn4⟩, ⟨H6, hp2.1⟩, hn6⟩, hn7⟩,
      fun _ => FnDeriv.arctanh ic H6 rfl, fun _ => FnDeriv.arctanh ic H6 rfl⟩, ?_⟩
  have hn8 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn9 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn10 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)) (hn3)
  have hn11 : p + 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(c ^ 2 * d)) * x ^ 2 = D3 at *
  generalize eD4 : p + 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule69_listRule61_fractional_real : rule69_listRule61.HoldsF .real :=
    rule69_listRule61_reduction Laws.real .real .real

theorem rule69_listRule61_fractional_complex : rule69_listRule61.HoldsF .complex :=
    rule69_listRule61_reduction Laws.complex .complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule72_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule72.conditions rule72.body rule72.result rule72.integrals := by
  refine L.reduction (derivative% rule72) rfl (by decide) fun env hc x hF => ?_
  simp only [rule72, OSR.Toolkit.Statements.lp47HyperRules_mul,
      OSR.Toolkit.Statements.lp47HyperRules_pow, OSR.Toolkit.Statements.lp47HyperRules_add,
      OSR.Rubi.S7_3_4.lp47HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Ho1, H1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H2, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn2 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn4 : 4 * c ^ 3 * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * c ^ 3 * d * (q + 1) ^ 2 = 4 * d * (q + 1) ^ 2 * c ^ 3 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hn2))
        (pow_ne_zero _ hn3)
  have hn5 : 2 * c ^ 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * c ^ 2 * d * (q + 1) = 2 * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  refine ⟨⟨hp1.1, H3, H4⟩, ⟨⟨⟨⟨hp1.1, hn4⟩, ⟨hp1.1, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H3 (by linear_combination c * h)
  have hn7 : q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn3)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule72_fractional_real : rule72.HoldsF .real := rule72_reduction Laws.real .real .real

theorem rule72_fractional_complex : rule72.HoldsF .complex :=
    rule72_reduction Laws.complex .complex .complex

theorem rule76_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule76.conditions rule76.body rule76.result rule76.integrals := by
  refine L.reduction (derivative% rule76) rfl (by decide) fun env hc x hF => ?_
  simp only [rule76, OSR.Toolkit.Statements.lp49HyperRules_mul,
      OSR.Toolkit.Statements.lp49HyperRules_pow, OSR.Toolkit.Statements.lp49HyperRules_add,
      OSR.Rubi.S7_3_4.lp49HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨hq1, hq2, Ho1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2 *
      (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1 + -1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 2) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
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
  refine ⟨⟨⟨hp6.1, hp1.1⟩, H3, H4⟩, ⟨⟨⟨⟨⟨H1, hp1.1⟩, hn4⟩, ⟨⟨hp2.1, hp1.1⟩, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn7 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn7))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X2 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X3 at *
  generalize eD1 : 1 + -(c * x)⁻¹ ^ 2 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule76_fractional_real : rule76.HoldsF .real := rule76_reduction Laws.real .real .real

theorem rule76_fractional_complex : rule76.HoldsF .complex :=
    rule76_reduction Laws.complex .complex .complex

end

end OSR.Rubi.S7_3_4
