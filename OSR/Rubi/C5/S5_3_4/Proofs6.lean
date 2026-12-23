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
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_4

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rule145_real : rule145.Holds .real := Toolkit.rightWeight _ _ _ _

theorem rule145_complex : rule145.Holds .complex := Toolkit.rightWeight _ _ _ _

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule147_real : rule147.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule147.conditions rule147.body rule147.result rule147.integrals
  intro env gs t source
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule147.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [rule147,Defined,eval,Interp.real] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := S5_3.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule147.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [rule147,Defined,eval,Interp.real] at hz;tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    have lz := (gp z h).ne'
    simp only [rule147, List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule147,Defined,eval,Interp.real,hz,lz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule147,Defined,eval,Interp.real,recEnv,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show rule147.integrals[0]! ∈ rule147.integrals by simp [rule147])
    have s2 := slopes _ (show rule147.integrals[1]! ∈ rule147.integrals by simp [rule147])
    norm_num [rule147,Defined,eval,Interp.real,recEnv] at s1 s2 ⊢
    have l0 := (gp t source.self_of_nhds).ne'
    have lg := ((Real.hasDerivAt_log l0).comp t (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")))
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have ans := ((((hasDerivAt_id' t).mul lSlope).mul aSlope).add (s1.const_mul (2*env "e"*env "g")).neg).add (s2.const_mul (env "b"*env "c"))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq]
      simp only [pow_one,div_eq_mul_inv]
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log (env "f"+env "g"*t^2) = B
      field_simp [l0,den]; ring

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi534r140_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule152.conditions rule152.body rule152.result rule152.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule152, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rule152, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rule152, Defined, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
  · simp only [rule152, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule152.integrals.map (·.1)) Φ "x" w) rule152.result) =
        fun w => eval I env (.var "d") * Φ "I1" w + eval I env (.var "e") * Φ "I2" w := by
      funext w; simp [rule152, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule152, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    try ring

theorem rubi534r138_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule150.conditions rule150.body rule150.result rule150.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule150, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rule150, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rule150, Defined, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
  · simp only [rule150, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule150.integrals.map (·.1)) Φ "x" w) rule150.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rule150, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule150, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    try ring

theorem rubi534r132_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule144.conditions rule144.body rule144.result rule144.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule144, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rule144, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rule144, Defined, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
  · simp only [rule144, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule144.integrals.map (·.1)) Φ "x" w) rule144.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rule144, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule144, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    try ring

theorem rule152_real : rule152.Holds .real := rubi534r140_holds Interp.real

theorem rule152_complex : rule152.Holds .complex := rubi534r140_holds Interp.complex

theorem rule150_real : rule150.Holds .real := rubi534r138_holds Interp.real

theorem rule150_complex : rule150.Holds .complex := rubi534r138_holds Interp.complex

theorem rule144_real : rule144.Holds .real := rubi534r132_holds Interp.real

theorem rule144_complex : rule144.Holds .complex := rubi534r132_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule146_real : rule146.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule146.conditions rule146.body rule146.result rule146.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule146.body →
      0 < env "f" + env "g" * w ^ 2 ∧ True := by
    intro w h
    simp [rule146, Defined, eval, Interp.real, i2] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨hP, -⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule146, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hPw : env "f" + env "g" * w ^ 2 ≠ 0 := ne_of_gt hb.1
      have hDw' : (1 + (env "c" * w) ^ 2) ≠ 0 := (by positivity)
      simp [Defined, eval, Interp.real, i2, im1, hb.1, hPw]
      first | done | tauto | (intro h0; apply hDw'; linear_combination h0) | (refine ⟨?_, ?_⟩ <;> first | tauto | (intro h0; apply hDw'; linear_combination h0)) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule146, Defined, eval, recEnv, Interp.real, i2, hb.1]
    first | done | tauto | (trace_state; sorry)
  · simp only [rule146, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ 2 * (env "a" + env "b" * Real.arctan (env "c" * t)) * (env "f" + env "g" * t ^ 2)⁻¹) t := by
      convert hΦ1 using 1; simp [eval, Interp.real, i2, im1]
    have hΦ2' : HasDerivAt (Φ "I2") (t * (env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (1 + (env "c" * t) ^ 2)⁻¹) t := by
      convert hΦ2 using 1; simp [eval, Interp.real, i2, im1]; first | ring1 | (left; ring1) | (congr 1; ring1) | (trace_state; sorry)
    have hfun : (fun w => eval Interp.real (recEnv env (rule146.integrals.map (·.1)) Φ "x" w) rule146.result) =
        fun w => w * (env "d" + env "e" * Real.log (env "f" + env "g" * w ^ 2)) * (env "a" + env "b" * Real.arctan (env "c" * w)) + -1 * 2 * env "e" * env "g" * Φ "I1" w + -1 * env "b" * env "c" * Φ "I2" w := by
      funext w; simp [rule146, eval, recEnv, Interp.real, i2]
    have hEF : eval Interp.real (Function.update env "x" t) rule146.body = (env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (env "a" + env "b" * Real.arctan (env "c" * t)) := by
      simp [rule146, eval, Interp.real, i2]
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "f" + env "g" * w ^ 2) (env "g" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")
    have hL := ((hPd.log (ne_of_gt hP)).const_mul (env "e")).const_add (env "d")
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Real.hasDerivAt_arctan' _).comp t hcx).const_mul (env "b")).const_add (env "a")
    refine ((((hasDerivAt_id t).mul hL).mul hM).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [id, Function.comp_def, Pi.mul_apply]
    have hPt : env "f" + env "g" * t ^ 2 ≠ 0 := ne_of_gt hP
    have hDt' : (1 + (env "c" * t) ^ 2) ≠ 0 := (by positivity)
    generalize Real.arctan (env "c" * t) = AT
    generalize Real.log (env "f" + env "g" * t ^ 2) = LG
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

theorem rule151_real : rule151.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule151.conditions rule151.body rule151.result rule151.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule151, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule151, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule151, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule151, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule151, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rule151, eval, recEnv, Interp.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "a")).add (hΦ2.const_mul (env "b")))
    convert hD using 1
    · funext v
      simp [rule151, eval, recEnv, Interp.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule151, eval, Interp.real, i2, im1] at hΦ1 ⊢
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

theorem rule151_complex : rule151.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule151.conditions rule151.body rule151.result rule151.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule151, Defined, eval, Interp.complex, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule151, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule151, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule151, Defined, eval, recEnv, Interp.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule151, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rule151, eval, recEnv, Interp.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "a")).add (hΦ2.const_mul (env "b")))
    convert hD using 1
    · funext v
      simp [rule151, eval, recEnv, Interp.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule151, eval, Interp.complex, i2, im1] at hΦ1 ⊢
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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.4 #132: splitting into two integrals. -/
theorem rubi534r132_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule144.conditions
      rule144.body rule144.result
      rule144.integrals := by
  intro env _ t hF
  simp [rule144, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨ P.powDefined (1 + (c * P.pow x n) ^ 2)
    (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdi h1 h2
  generalize I.arctan (c * P.pow t n) = z1 at *
  generalize I.ln (d * P.pow t m) = ln1 at *
  generalize P.pow t m = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2) ^ 2 = 1 + c ^ 2 * W2 ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  field_simp

theorem rule144_fractional_real : rule144.HoldsF .real :=
  rubi534r132_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real LogCalc.real

omit [CharZero 𝕜] in
/-- 5.3.4 #145: splitting into two integrals. -/
theorem cotLogSplit_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule145.conditions
      rule145.body rule145.result
      rule145.integrals := by
  intro env _ t hF
  simp [rule145, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  have hbei : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (c * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbe.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hbei0 := K.ne_of_closed_neg_one hbei.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbei h1 h2
  generalize I.arctan ((c * P.pow t n)⁻¹) = z1 at *
  generalize I.ln (d * P.pow t m) = ln1 at *
  generalize P.pow t m = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2)⁻¹ ^ 2 = (1 + c ^ 2 * W2 ^ 2) * ((c * W2) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * W2 ^ 2 ≠ 0 := left_ne_zero_of_mul hbei0
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  field_simp

theorem rule145_fractional_real : rule145.HoldsF .real :=
  cotLogSplit_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real LogCalc.real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule138_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule138.conditions rule138.body rule138.result rule138.integrals :=
        by
  refine L.reduction (derivative% rule138) rfl (by decide) fun env hc x hF => ?_
  simp only [rule138, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "q" = q, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨⟨H6, H7⟩, H8⟩, H9, H10⟩, H11⟩ := hF
  have hn1 : a + I.arctan (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.arctan (c * x)⁻¹) (e := (k2 : 𝕜)) (r := (a + I.arctan (c
      * x)⁻¹ * b) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, ])
  have hn2 : a + I.arctan (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.arctan (c * x)) (e := (k1 : 𝕜)) (r := (a + I.arctan (c
      * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  have hz1 : (a + I.arctan (c * x)⁻¹ * b) ^ (k2 + 1) = (a + I.arctan (c * x)⁻¹ * b) ^ k2
      * (a + I.arctan (c * x)⁻¹
      * b) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := a + b * I.arctan (c
      * x)⁻¹) (e := (k2 : 𝕜) + 1) (r := (a + I.arctan (c * x)⁻¹ * b) ^ k2 * (a + I.arctan (c
      * x)⁻¹ * b)) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, hz1])
  have hp4 := L.int_pow (v := a + b * I.arctan (c
      * x)⁻¹) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.arctan (c * x)⁻¹
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, ])
  have hz2 : (a + I.arctan (c * x) * b) ^ (k1 - 1) = (a + I.arctan (c * x) * b) ^ k1
      * (a + I.arctan (c * x)
      * b)⁻¹ := zpow_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.int_pow (v := a + b * I.arctan (c
      * x)) (e := (k1 : 𝕜) + -1) (r := (a + I.arctan (c * x) * b) ^ k1 * (a + I.arctan (c * x)
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, hz2])
  have hp6 := L.int_pow (v := a + b * I.arctan (c * x)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.arctan (c * x) * b) ^ k1 * (a + I.arctan (c * x)
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 1 1
      (by decide) Ho1' Hg1 (by push_cast; linear_combination (1) * h0))
      (fun Ho1' => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination (1) * (h0 - (1) * Ho1')))
  have hn4 : b * c * d * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * d * ((k2 : 𝕜) + 1) = b * c * d * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H4)) (hn3)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨H6, H7⟩, hp3.1⟩, H9, hp6.1⟩, H11⟩, ⟨⟨⟨⟨⟨⟨H6, H7⟩, hp3.1⟩, H9, hp2.1⟩, hn4⟩, hn5⟩,
      fun _ => FnDeriv.arctan ac H7 rfl, fun _ => FnDeriv.arctan ac H9 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H6 (by linear_combination c * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H7)
  have hn7 : a + I.arctan (c * x) * b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H9)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize I.arctan (c * x) = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize (a + X2 * b) ^ k1 = X4 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : a + X2 * b = D2 at *
  generalize eD3 : 1 + (c * x) ^ 2 = D3 at *
  generalize eD4 : (k2 : 𝕜) + 1 = D4 at *
  generalize eD5 : d + c ^ 2 * d * x ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule138_v2fractional_real : CRule.HoldsFX rule138.heads rule138 .real :=
  ⟨by simp [Supported, rule138.heads], fun E _ =>
    rule138_reduction (Laws.realWith E) (OrderLaws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule138_v2fractional_complex : CRule.HoldsFX rule138.heads rule138 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule138.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule138_reduction (Laws.offLog E) (OrderLaws.offLog E) (ArctanCalc.offLog E)

theorem rule139_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule139.conditions rule139.body rule139.result rule139.integrals :=
        by
  refine L.reduction (derivative% rule139) rfl (by decide) fun env hc x hF => ?_
  simp only [rule139, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "q" = q, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hn1 : a + I.arctan (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.arctan (c * x)) (e := (k2 : 𝕜)) (r := (a + I.arctan (c
      * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  have hn2 : a + I.arctan (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.arctan (c * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.arctan (c
      * x)⁻¹ * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, ])
  have hz1 : (a + I.arctan (c * x) * b) ^ (k2 + 1) = (a + I.arctan (c * x) * b) ^ k2
      * (a + I.arctan (c * x)
      * b) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := a + b * I.arctan (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.arctan (c * x) * b) ^ k2 * (a + I.arctan (c * x)
      * b)) (k2 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, hz1])
  have hp4 := L.int_pow (v := a + b * I.arctan (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.arctan (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H7))
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  have hz2 : (a + I.arctan (c * x)⁻¹ * b) ^ (k1 - 1) = (a + I.arctan (c * x)⁻¹ * b) ^ k1
      * (a + I.arctan (c * x)⁻¹
      * b)⁻¹ := zpow_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.int_pow (v := a + b * I.arctan (c
      * x)⁻¹) (e := (k1 : 𝕜) + -1) (r := (a + I.arctan (c * x)⁻¹ * b) ^ k1 * (a + I.arctan (c
      * x)⁻¹ * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, hz2])
  have hp6 := L.int_pow (v := a + b * I.arctan (c * x)⁻¹) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.arctan (c * x)⁻¹ * b) ^ k1 * (a + I.arctan (c * x)⁻¹
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 1 1
      (by decide) Ho1' Hg1 (by push_cast; linear_combination (1) * h0))
      (fun Ho1' => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination (1) * (h0 - (1) * Ho1')))
  have hn4 : b * c * d * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * d * ((k2 : 𝕜) + 1) = b * c * d * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H4)) (hn3)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨H6, hp3.1⟩, ⟨H8, H9⟩, hp6.1⟩, H11⟩, ⟨⟨⟨⟨⟨H6, hp3.1⟩, ⟨H8, H9⟩, hp2.1⟩, hn4⟩, hn5⟩,
      fun _ => FnDeriv.arctan ac H6 rfl, fun _ => FnDeriv.arctan ac H9 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H8 (by linear_combination c * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H6)
  have hn7 : a + I.arctan (c * x)⁻¹ * b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx2 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H9)
  generalize I.arctan (c * x) = X1 at *
  generalize I.arctan (c * x)⁻¹ = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize (a + X2 * b) ^ k1 = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : a + X2 * b = D2 at *
  generalize eD3 : 1 + (c * x)⁻¹ ^ 2 = D3 at *
  generalize eD4 : (k2 : 𝕜) + 1 = D4 at *
  generalize eD5 : d + c ^ 2 * d * x ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule139_v2fractional_real : CRule.HoldsFX rule139.heads rule139 .real :=
  ⟨by simp [Supported, rule139.heads], fun E _ =>
    rule139_reduction (Laws.realWith E) (OrderLaws.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule139_v2fractional_complex : CRule.HoldsFX rule139.heads rule139 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule139.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule139_reduction (Laws.offLog E) (OrderLaws.offLog E) (ArctanCalc.offLog E)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule144_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule144.conditions rule144.body rule144.result rule144.integrals :=
        by
  refine L.reduction (derivative% rule144) rfl (by decide) fun env hc x hF => ?_
  simp only [rule144, Conds, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, H2⟩, (L.pow.ne_zero _ _ H1)⟩, ⟨⟨H1, H2⟩, H3, H4⟩, (L.pow.ne_zero _ _ H1)⟩, ?_⟩
  ring

theorem rule144_fractional_complex : rule144.HoldsF .complex := rule144_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule145_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule145.conditions rule145.body rule145.result rule145.integrals :=
        by
  refine L.reduction (derivative% rule145) rfl (by decide) fun env hc x hF => ?_
  simp only [rule145, OSR.Toolkit.Statements.lp42HyperRules_mul,
      OSR.Toolkit.Statements.lp42HyperRules_ln, OSR.Toolkit.Statements.lp42HyperRules_pow,
      OSR.Toolkit.Statements.lp42HyperRules_add, OSR.Toolkit.Statements.lp42HyperRules_atan, Conds,
      Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6⟩ := hF
  refine ⟨⟨⟨⟨H1, H2⟩, (L.pow.ne_zero _ _ H1)⟩, ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, (L.pow.ne_zero _ _ H1)⟩,
      ?_⟩
  ring

theorem rule145_fractional_complex : rule145.HoldsF .complex := rule145_reduction Laws.complex

end

end OSR.Rubi.S5_3_4
