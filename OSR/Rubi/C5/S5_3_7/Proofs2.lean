module

public import OSR.Toolkit.LinearCombinationArctan
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.HyperbolicSine
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.InverseTangent
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_7

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rule46_real : rule46.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule46.conditions rule46.body rule46.result rule46.integrals
  intro env guards t source
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rule46,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
  · filter_upwards [source] with w hw
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    all_goals grind
  · simp only [rule46,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at ht
    have hang := ((OSR.Lp41HyperAngles.cotTanh (env "a"+env "b"*t) (by tauto))).comp t hphase
    have hex := (hasDerivAt_id t).mul hang
    have hres := hΦ.const_mul (env "b")
    apply (hex.add hres).congr_deriv
    simp only [Function.comp_apply,id_eq,one_mul,dbl]
    ring

theorem rule48_real : rule48.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule48.conditions rule48.body rule48.result rule48.integrals
  intro env guards t source
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rule48,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [rule48,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
  · filter_upwards [source] with w hw
    norm_num [rule48,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    all_goals grind
  · simp only [rule48,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [rule48,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [rule48,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at ht
    have hang := ((OSR.Lp41HyperAngles.cotCoth (env "a"+env "b"*t))).comp t hphase
    have hex := (hasDerivAt_id t).mul hang
    have hres := hΦ.const_mul (env "b")
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,id_eq,one_mul,dbl]
    ring

/-- `S5_3_7.rule50_nondegenerate`, stated through its shared definition. -/
def rule50_nondegenerate : CRule := Toolkit.weightedCotTanhNondeg

theorem rule50_nondegenerate_real : rule50_nondegenerate.Holds .real := by
  show Toolkit.weightedCotTanhNondeg.Holds .real
  change AntiderivRecHolds Interp.real "x" Toolkit.weightedCotTanhNondeg.conditions Toolkit.weightedCotTanhNondeg.body Toolkit.weightedCotTanhNondeg.result Toolkit.weightedCotTanhNondeg.integrals
  intro env guards t source
  have one := guards (.int (.var "m")) (by simp [Toolkit.weightedCotTanhNondeg, rule50, Toolkit.lp41HyperRules_corrected])
  obtain ⟨_,m,hm⟩ := one
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have gp := guards (.gt (.var "m") (.int 0)) (by simp [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected])
  have gf := guards Toolkit.slopeGuard (by simp [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected])
  norm_num [Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real] at gp gf
  have hmpos : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hp : (0:ℤ) ≤ m+1 := by omega
  have mp : env "m"+1 ≠ 0 := by linarith
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    grind
  · filter_upwards [source] with w hw
    norm_num [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    all_goals grind
  · simp only [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at ht
    have hang := ((OSR.Lp41HyperAngles.cotTanh (env "a"+env "b"*t) (by tauto))).comp t hphase
    have lin : HasDerivAt (fun w:ℝ => env "e"+env "f"*w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hp)).comp t lin
    have hex := (hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)
    have hres := hΦ.const_mul (env "b"*((env "m"+1)⁻¹*(env "f")⁻¹))
    apply (hex.add hres).congr_deriv
    simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_one,dbl]
    rw [← em]
    field_simp [gf,mp]
    all_goals ring

end

section
attribute [local simp] _root_.OSR.Toolkit.tanh_one _root_.OSR.Toolkit.real_sinh_one_ne_zero _root_.OSR.Toolkit.sin_at _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.coth_one _root_.OSR.Toolkit.cot_at _root_.OSR.Toolkit.cos_at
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_7_r47 with non-degeneracy conditions (numerically checked) -/
def rule49_nondegenerate : CRule where
  id := "integration.rubi_5_3_7_r47_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9715
  description := "RUBI 5.3.7 #47"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#47"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

theorem rule49_nondegenerate_real : rule49_nondegenerate.Holds .real := by
  apply openDerivative rule49_nondegenerate.body (explicitPart rule49_nondegenerate.result)
    (rule49_nondegenerate.integrals[0]!).2 (coefficient rule49_nondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  have hg := hc _ (show rule49_nondegenerate.conditions[0]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  obtain ⟨_, m, hm⟩ := hg
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have gp := hc _ (show rule49_nondegenerate.conditions[1]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  have gd := hc _ (show rule49_nondegenerate.conditions[2]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  norm_num [rule49_nondegenerate, Cond.Holds, eval, Defined, Interp.real] at gp gd
  have hmp : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hmpos : 0 ≤ m+1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rule49_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]; tauto
  · filter_upwards [hF] with v hv
    norm_num [rule49_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu] at hv ⊢
    grind
  · have hphase := ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    have hlin := ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hang := (Toolkit.hasDerivAt_arctan_tanh (env "a"+env "b"*t)).comp t hphase
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hmpos)).comp t hlin
    norm_num [rule49_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]
    apply ((hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)).congr_deriv
    simp only [Function.comp_apply, id_eq, add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_one]
    rw [← em]
    rw [show 2*(env "a"+env "b"*t) = 2*env "a"+2*env "b"*t by ring]
    field_simp [gd.1, gd.2]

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

theorem rule45_real : rule45.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule45.conditions rule45.body rule45.result rule45.integrals
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by simp [Defined, eval, Interp.real]
  · exact Eventually.of_forall fun w => by simp [rule45, Defined, eval, recEnv, Interp.real]
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (Real.cosh (2 * (env "a" + env "b" * t)))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, Fn.sech]
      left; ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule45.integrals.map (·.1)) Φ "x" w) rule45.result) =
        fun w => w * Real.arctan (Real.tanh (env "a" + env "b" * w)) + -1 * env "b" * Φ "I1" w := by
      funext w; simp [rule45, eval, recEnv, Interp.real]
    have hEF : eval Interp.real (Function.update env "x" t) rule45.body =
        Real.arctan (Real.tanh (env "a" + env "b" * t)) := by
      simp [rule45, eval, Interp.real]
    rw [hfun, hEF]
    have hA := (Real.hasDerivAt_arctan' _).comp t (Toolkit.hasDerivAt_tanh_lin (env "a") (env "b") t)
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [id, one_mul, Function.comp_def]
    rw [Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hcs : Real.cosh (env "a" + env "b" * t) ^ 2 + Real.sinh (env "a" + env "b" * t) ^ 2 ≠ 0 := by positivity
    generalize Real.arctan (Real.tanh (env "a" + env "b" * t)) = AT
    generalize Real.sinh (env "a" + env "b" * t) = S at hcs ⊢
    generalize Real.cosh (env "a" + env "b" * t) = C at hc hcs ⊢
    field_simp
    ring

theorem rule47_real : rule47.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule47.conditions rule47.body rule47.result rule47.integrals
  intro env hc t hF
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule47.body →
      env "a" + env "b" * w ≠ 0 := by
    intro w h; simp [rule47, Defined, eval, Interp.real] at h; exact h
  have hs : Real.sinh (env "a" + env "b" * t) ≠ 0 := fun h => hBody t hF.self_of_nhds (Real.sinh_eq_zero.1 h)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule47, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by simp [Defined, eval, Interp.real]
  · filter_upwards [hF] with w hw
    have := hBody w hw
    simp [rule47, Defined, eval, recEnv, Interp.real, this]
  · simp only [rule47, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (Real.cosh (2 * (env "a" + env "b" * t)))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, Fn.sech]
      left; ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule47.integrals.map (·.1)) Φ "x" w) rule47.result) =
        fun w => w * Real.arctan (Fn.coth (env "a" + env "b" * w)) + env "b" * Φ "I1" w := by
      funext w; simp [rule47, eval, recEnv, Interp.real]
    have hEF : eval Interp.real (Function.update env "x" t) rule47.body =
        Real.arctan (Fn.coth (env "a" + env "b" * t)) := by
      simp [rule47, eval, Interp.real]
    rw [hfun, hEF]
    have hA := (Real.hasDerivAt_arctan' _).comp t (Toolkit.hasDerivAt_coth_lin (env "a") (env "b") t hs)
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [id, one_mul, Function.comp_def]
    have hct : Fn.coth (env "a" + env "b" * t) = Real.cosh (env "a" + env "b" * t) / Real.sinh (env "a" + env "b" * t) := by
      have hc : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      simp only [Fn.coth, Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [Real.cosh_two_mul, hct]
    have hcs : Real.cosh (env "a" + env "b" * t) ^ 2 + Real.sinh (env "a" + env "b" * t) ^ 2 ≠ 0 := by positivity
    generalize Real.arctan (Real.cosh (env "a" + env "b" * t) / Real.sinh (env "a" + env "b" * t)) = AT
    generalize Real.sinh (env "a" + env "b" * t) = S at hs hcs ⊢
    generalize Real.cosh (env "a" + env "b" * t) = C at hcs ⊢
    field_simp
    ring

end

end OSR.Rubi.S5_3_7

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S5_3_7.rule50_real : OSR.Rubi.S5_3_7.rule50.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_7.rule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_3_7.rule50, OSR.Rubi.S5_3_7.rule50_nondegenerate, OSR.Toolkit.weightedCotTanhNondeg, OSR.Toolkit.lp41HyperRules_corrected, OSR.Toolkit.slopeGuard]) (by simp)
    OSR.Rubi.S5_3_7.rule50_nondegenerate_real

theorem OSR.Rubi.S5_3_7.rule49_listRule47_real : OSR.Rubi.S5_3_7.rule49_listRule47.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_7.rule49_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S5_3_7.rule49_listRule47, OSR.Rubi.S5_3_7.rule49_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S5_3_7.rule49_listRule47])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S5_3_7.rule49_listRule47])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S5_3_7.rule49_listRule47])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S5_3_7.rule49_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S5_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule26_linear [CharZero 𝕜] (L : ArctanLaws I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "v" = v, env "s" = s, env "w" = w at *
  obtain ⟨hs, rfl, -⟩ := hc
  refine ⟨(L.half v s hs).1, ?_⟩
  rw [L.half_inv v s hs]
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_linear ArctanLaws.real

end

end OSR.Rubi.S5_3_7
