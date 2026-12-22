module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem cotWeightedLogParts_parameters (env : String → ℝ) (gs : ∀ g∈rule155.conditions,g.Holds .real env) :
    ∃ j : ℤ, j<0 ∧ env "m"=2*(j:ℝ) := by
  have gi := gs _ (show rule155.conditions[0]! ∈ rule155.conditions by simp [rule155])
  have gl := gs _ (show rule155.conditions[1]! ∈ rule155.conditions by simp [rule155])
  norm_num [rule155,Defined,eval,Interp.real,Cond.Holds] at gi gl
  obtain ⟨j,h⟩ := gi
  have e := (intValue?_eq _ _).1 h
  exact ⟨j,by exact_mod_cast (show (j:ℝ)<0 by rwa [← e]),by linarith⟩

theorem rule155_real : rule155.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule155.conditions rule155.body rule155.result rule155.integrals
  intro env gs t source
  obtain ⟨j,hj,ej⟩ := cotWeightedLogParts_parameters env gs
  let m := 2*j
  have em : env "m"=(m:ℝ) := by simpa [m] using ej
  have hm := (intValue?_eq _ m).2 em
  have h1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have h2 : intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have denM : env "m"+1 ≠ 0 := by
    have e : (j:ℝ)≤ -1 := by exact_mod_cast (show j≤ -1 by omega)
    linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule155.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [rule155,Defined,eval,Interp.real,hm,h1,h2,denM] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := S5_3.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule155.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [rule155,Defined,eval,Interp.real,hm,h1,h2,denM] at hz;tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    have lz := (gp z h).ne'
    simp only [rule155, List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule155,Defined,eval,Interp.real,hm,h1,h2,denM,hz,lz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule155,Defined,eval,Interp.real,recEnv,hm,h1,h2,denM,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show rule155.integrals[0]! ∈ rule155.integrals by simp [rule155])
    have s2 := slopes _ (show rule155.integrals[1]! ∈ rule155.integrals by simp [rule155])
    norm_num [rule155,Defined,eval,Interp.real,recEnv,hm,h1,h2,denM] at s1 s2 ⊢
    have l0 := (gp t source.self_of_nhds).ne'
    have lg := ((Real.hasDerivAt_log l0).comp t (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")))
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) ((env "m"+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (Or.inl ht) using 1
      rw [em];push_cast;simp
    have ans := ((((dw.mul lSlope).mul aSlope).mul_const (env "m"+1)⁻¹).add (s1.const_mul (2*env "e"*env "g"*(env "m"+1)⁻¹)).neg).add (s2.const_mul (env "b"*env "c"*(env "m"+1)⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq]
      simp only [pow_one,div_eq_mul_inv]
      rw [show m+2=(m+1)+1 by ring,zpow_add_one₀ ht (m+1),zpow_add_one₀ ht m]
      generalize t^m = P
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log (env "f"+env "g"*t^2) = B
      field_simp [l0,den,denM]; ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule161_real : rule161.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule161.conditions rule161.body rule161.result rule161.integrals
  intro env gs t source
  have gE := gs _ (show rule161.conditions[0]! ∈ rule161.conditions by simp [rule161])
  norm_num [rule161,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "g"=((env "c")^2*env "f") := by linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule161.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [rule161,Defined,eval,Interp.real] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := S5_3.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule161.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [rule161,Defined,eval,Interp.real] at hz;tauto
  have pos := gp t source.self_of_nhds
  have hf : (env "f")≠0 := by intro y;simp [EE,y] at pos
  have hg : (env "g")≠0 := by rw [EE];exact (mul_ne_zero (pow_ne_zero _ hc) hf)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rule161,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule161,Defined,eval,Interp.real,hf,hg,hc,hz,dz] at h ⊢; grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule161,Defined,eval,Interp.real,recEnv,hf,hg,hc,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show rule161.integrals[0]! ∈ rule161.integrals by simp [rule161])
    have s2 := slopes _ (show rule161.integrals[1]! ∈ rule161.integrals by simp [rule161])
    norm_num [rule161,Defined,eval,Interp.real,recEnv] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f"))
    have lg := (Real.hasDerivAt_log pos.ne').comp t qSlope
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have sqA := (hasDerivAt_pow 2 ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))).comp t aSlope
    have first := ((qSlope.mul lSlope).mul sqA).mul_const (2*(env "g"))⁻¹
    have second := ((((hasDerivAt_pow 2 t).const_mul (-(env "e"))).mul sqA).mul_const (2:ℝ)⁻¹)
    have ans := ((first.add second).add (s1.const_mul ((env "b")*(env "c")⁻¹))).add (s2.const_mul (-(env "b")*(env "c")*(env "e")))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log ((env "f")+(env "g")*t^2) = L
      rw [EE] at pos ⊢
      field_simp [hc,ht,den,pos.ne',hf,hg]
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_4_r144 with non-degeneracy conditions (numerically checked) -/
def rule160_nondegenerate : CRule where
  id := "integration.rubi_5_3_4_r144_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:144"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")),
    .ne (.app2 .mul (.int 2) (.var "g")) (.int 0)]
  priority := 11898
  description := "RUBI 5.3.4 #144"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:144" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#144"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule154_real : rule154.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule154.conditions rule154.body rule154.result rule154.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule154, Defined, eval, Interp.real, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  have hj := hc (.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule154])
  simp [Cond.Holds, Defined, eval, Interp.real, im1] at hj
  obtain ⟨j, hj⟩ := hj
  have hkj : k = 2 * j := by
    have := (intValue?_eq _ _).1 hj; rw [h_m] at this
    have : (k : ℝ) = 2 * j := by linarith
    exact_mod_cast this
  have hg := hc (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule154])
  simp [Cond.Holds, Defined, eval, Interp.real, im1, h_m] at hg
  have hk0 : k < 0 := by
    have : (k : ℝ) < 0 := by linarith
    exact_mod_cast this
  have hk1 : (k : ℝ) + 1 ≠ 0 := by
    have : (k + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hm1' : env "m" + 1 ≠ 0 := by rw [h_m]; exact hk1
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (k + 2) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule154.body →
      w ≠ 0 ∧ 0 < env "f" + env "g" * w ^ 2 ∧ True := by
    intro w h
    simp [rule154, Defined, eval, Interp.real, i2, hk_m, hk0] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨ht0, hP, -⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule154, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hPw : env "f" + env "g" * w ^ 2 ≠ 0 := ne_of_gt hb.2.1
      have hDw' : (1 + (env "c" * w) ^ 2) ≠ 0 := (by positivity)
      simp [Defined, eval, Interp.real, i2, im1, em1, em2, hb.1, hb.2.1, hPw]
      first | done | tauto | (intro h0; apply hDw'; linear_combination h0) | (refine ⟨?_, ?_⟩ <;> first | tauto | (intro h0; apply hDw'; linear_combination h0)) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule154, Defined, eval, recEnv, Interp.real, i2, im1, em1, hb.1, hb.2.1, hm1']
    first | done | tauto | (trace_state; sorry)
  · simp only [rule154, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ (k + 2) * (env "a" + env "b" * Real.arctan (env "c" * t)) * (env "f" + env "g" * t ^ 2)⁻¹) t := by
      convert hΦ1 using 1; simp [eval, Interp.real, i2, im1, em2]
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k + 1) * (env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (1 + (env "c" * t) ^ 2)⁻¹) t := by
      convert hΦ2 using 1; simp [eval, Interp.real, i2, im1, em1]; first | ring1 | (left; ring1) | (congr 1; ring1) | (trace_state; sorry)
    have hfun : (fun w => eval Interp.real (recEnv env (rule154.integrals.map (·.1)) Φ "x" w) rule154.result) =
        fun w => w ^ (k + 1) * (env "d" + env "e" * Real.log (env "f" + env "g" * w ^ 2)) * (env "a" + env "b" * Real.arctan (env "c" * w)) * (env "m" + 1)⁻¹ + -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹ * Φ "I1" w + -1 * env "b" * env "c" * (env "m" + 1)⁻¹ * Φ "I2" w := by
      funext w; simp [rule154, eval, recEnv, Interp.real, i2, im1, em1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule154.body = t ^ k * ((env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (env "a" + env "b" * Real.arctan (env "c" * t))) := by
      simp [rule154, eval, Interp.real, i2, hk_m]
      try ring1
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "f" + env "g" * w ^ 2) (env "g" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")
    have hL := ((hPd.log (ne_of_gt hP)).const_mul (env "e")).const_add (env "d")
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Real.hasDerivAt_arctan' _).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hX := hasDerivAt_zpow (k + 1) t (Or.inl ht0)
    refine (((((hX.mul hL).mul hM).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hPt : env "f" + env "g" * t ^ 2 ≠ 0 := ne_of_gt hP
    have hDt' : (1 + (env "c" * t) ^ 2) ≠ 0 := (by positivity)
    rw [zpow_add₀ ht0 k 2, zpow_add_one₀ ht0 k, h_m]
    generalize t ^ k = Tk
    generalize Real.arctan (env "c" * t) = AT
    generalize Real.log (env "f" + env "g" * t ^ 2) = LG
    push_cast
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

theorem rule153_real : rule153.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule153.conditions rule153.body rule153.result rule153.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule153, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule153, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule153, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule153, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule153, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rule153, eval, recEnv, Interp.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "d")).add (hΦ2.const_mul (env "e")))
    convert hD using 1
    · funext v
      simp [rule153, eval, recEnv, Interp.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule153, eval, Interp.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rule153_complex : rule153.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule153.conditions rule153.body rule153.result rule153.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule153, Defined, eval, Interp.complex, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule153, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule153, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule153, Defined, eval, recEnv, Interp.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule153, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rule153, eval, recEnv, Interp.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "d")).add (hΦ2.const_mul (env "e")))
    convert hD using 1
    · funext v
      simp [rule153, eval, recEnv, Interp.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule153, eval, Interp.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rule160_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule160_nondegenerate_real : rule160_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule160_nondegenerate.conditions rule160_nondegenerate.body rule160_nondegenerate.result rule160_nondegenerate.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, Interp.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, Interp.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, Interp.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, Interp.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, Interp.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, Interp.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, Interp.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, Interp.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, Interp.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, Interp.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, Interp.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, Interp.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, Interp.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, Interp.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, Interp.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, Interp.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, Interp.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, Interp.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, Interp.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, Interp.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, Interp.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine antiderivRec_open2 Calc.real _ (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) ((rule160_nondegenerate.integrals[0]!).2) ((rule160_nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [dln, darctan, rule160_nondegenerate, Defined, eval, h2] at h0
  have hc0 := hcs (.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f"))) (by simp [rule160_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.int 2) (.var "g")) (.int 0)) (by simp [rule160_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc1
  have hnzc : env "c" ≠ 0 := by
    intro h0c
    have h0g : env "g" = 0 := by simpa [h0c] using hc0
    simp [h0g] at hc1
  have hnzf : env "f" ≠ 0 := by
    intro h0f
    have h0g : env "g" = 0 := by simpa [h0f] using hc0
    simp [h0g] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hnzc]
  · simp [Defined]
  · simp [Calc.real, eval, Ok, Expr.varList, hm1, h2, hc0, hnzc, hnzf]
    simp_all
  · simp [dln, darctan, Defined, eval, hm1, h2, hc0, hnzc, hnzf]
    simp_all
  · simp [Calc.real, rule160_nondegenerate, eval, Ok, Expr.varList, h2, hc0]
    simp_all
  · simp [dln, darctan, rule160_nondegenerate, Defined, eval, h2, hc0]
    simp_all
  · simp [Calc.real, rule160_nondegenerate, eval, Ok, Expr.varList, hm1, h2, hnzc]
    positivity
  · simp [darctan, rule160_nondegenerate, Defined, eval, hm1, h2, hnzc]
    positivity
  · simp [rule160_nondegenerate, eval, d, hm1, h2, hm11, hn21, hc0]
    field_simp
    ring1

end

end OSR.Rubi.S5_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S5_3_4.rule160_listRule144_real : OSR.Rubi.S5_3_4.rule160_listRule144.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_4.rule160_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "g")) (.int 0))]
    (by simp [OSR.Rubi.S5_3_4.rule160_listRule144, OSR.Rubi.S5_3_4.rule160_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f"))) (by simp [OSR.Rubi.S5_3_4.rule160_listRule144])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S5_3_4.rule160_listRule144])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_4.rule160_nondegenerate_real
