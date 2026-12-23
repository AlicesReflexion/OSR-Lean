module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_2.Lemmas
public import OSR.Rubi.C4.S4_1_2_3.Stated
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealTrigRule
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ConstantAngle

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_2_3

section
attribute [local simp] _root_.OSR.Toolkit.sin3_2 _root_.OSR.Toolkit.sin3_1 _root_.OSR.Toolkit.sin2_1 _root_.OSR.Toolkit.sin1_2 _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.logThree _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.cos3_2 _root_.OSR.Toolkit.cos3_1 _root_.OSR.Toolkit.cos2_1 _root_.OSR.Toolkit.cos1_2 _root_.OSR.Toolkit.cos1_1 _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.S4_3_9.nearNonzero; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem scalar_4_1_2_3_r15 (a b c d s : ℝ)
    (g0 : ¬b * c + -(a * d) = 0)
    (_g1 : a ^ 2 + -b ^ 2 = 0)
    (g2 : b * c + a * d = 0)
    (hw : 0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬s = 0 ∧ ¬√(c + d * s) = 0)
    : ¬c = 0 ∧ (0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬√(c + d * s) = 0) ∧ ((0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬s = 0) ∧ √(a + b * s) * ((√(c + d * s))⁻¹ * (s)⁻¹) = -(d * (c)⁻¹ * (√(a + b * s) * (√(c + d * s))⁻¹)) + (c)⁻¹ * (√(a + b * s) * √(c + d * s) * (s)⁻¹) := by
  casesm* _ ∧ _
  have hu := Real.sq_sqrt (show 0 ≤ a + b * s by assumption)
  generalize √(a + b * s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c + d * s by assumption)
  generalize √(c + d * s) = v at *
  have hc : c ≠ 0 := by intro h; subst c; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rule15_source_real : rule15_source.Holds .real := by
  apply Toolkit.pointwise rule15_source.body (rule15_source.integrals[0]!).2 (rule15_source.integrals[1]!).2 (Toolkit.firstCoeff rule15_source.result) (Toolkit.secondCoeff rule15_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule15_source.conditions[0]! ∈ rule15_source.conditions by simp [rule15_source])
  have g1 := guards _ (show rule15_source.conditions[1]! ∈ rule15_source.conditions by simp [rule15_source])
  have g2 := guards _ (show rule15_source.conditions[2]! ∈ rule15_source.conditions by simp [rule15_source])
  norm_num [rule15_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  exact scalar_4_1_2_3_r15 _ _ _ _ _ g0 g1 g2 hw

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def _root_.OSR.Handoff.Lp37SineRoot.Helpers.extra : Cond :=
  .or (.ne (.var "f") (.int 0))
    (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0))

theorem scalar (a b c d s : ℝ) (hc : c ≠ 0) (hw : 0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬s = 0 ∧ ¬√(c + d * s) = 0) (hp : 0 < a+b*s) : ¬c = 0 ∧ ((0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0) ∧ (0 ≤ c + d * s ∧ 0 ≤ a + b * s ∧ ¬s = 0 ∧ ¬√(a + b * s) = 0) ∧ √(a + b * s) * ((√(c + d * s))⁻¹ * (s)⁻¹) = (b * c + -(a * d)) * (c)⁻¹ * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) + a * (c)⁻¹ * (√(c + d * s) * ((√(a + b * s))⁻¹ * (s)⁻¹)) := by
  casesm* _ ∧ _
  have un := Real.sqrt_ne_zero'.2 hp
  have hu := Real.sq_sqrt hp.le
  generalize √(a+b*s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c+d*s by assumption)
  generalize √(c+d*s) = v at *
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rule17_source_real : rule17_source.Holds .real := by
  let R := rule17_source
  apply Toolkit.holds_of_two_local_residuals R.body (R.integrals[0]!).2 (R.integrals[1]!).2 (Toolkit.firstCoeff R.result)
    (Toolkit.secondCoeff R.result) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show R.conditions[0]! ∈ R.conditions by simp [rule17_source, R])
  have g2 := guards _ (show R.conditions[2]! ∈ R.conditions by simp [rule17_source, R])
  have g3 := guards _ (show R.conditions[1]! ∈ R.conditions by simp [rule17_source, R])
  have hw := source.self_of_nhds
  norm_num [R,rule17_source,rule17_source,_root_.OSR.Handoff.Lp37SineRoot.Helpers.extra,Toolkit.firstCoeff,Toolkit.secondCoeff,Cond.Holds,Defined,eval,Interp.real] at hw g1 g2 g3 ⊢
  have near : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * Real.sin (env "e" + env "f"*w) := by
    filter_upwards [source] with v hv
    norm_num [R,rule17_source,rule17_source, Defined,eval,Interp.real] at hv
    tauto
  exact scalar _ _ _ _ _ g2 hw (Toolkit.sine_radicand_pos g1 g3 near)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- `S4_1_2_3.rule21_source`, stated through its shared definition. -/
def rule21_source : CRule := { Toolkit.rubi_4_1_2_3_r21 with
  conditions := OSR.Toolkit.rubi_4_1_2_3_r21.conditions ++
    [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rule19_source_real : rule19_source.Holds .real := by
  let r := rule19_source
  intro env guards t source
  have g0 := guards _ (show r.conditions[0]! ∈ r.conditions by simp [r,rule19_source])
  have g1 := guards _ (show r.conditions[1]! ∈ r.conditions by simp [r,rule19_source])
  have g2 := guards _ (show r.conditions[2]! ∈ r.conditions by simp [r,rule19_source])
  norm_num [r,rule19_source,Cond.Holds, Defined, eval, Interp.real] at g0 g1 g2
  have ad : env "b"*env "c" + env "a"*env "d" = 0 := by
    apply (mul_eq_zero.mp (show (env "b"*env "c" + -(env "a"*env "d")) *
      (env "b"*env "c" + env "a"*env "d") = 0 by grobner)).resolve_left g0
  have domains : ∀ᶠ w in 𝓝 t, Real.sin (Toolkit.lp37TrigSineChart_phase env w) ≠ 0 ∧ S4_1_2.prodRad env w ≠ 0 ∧ Real.cos (Toolkit.lp37TrigSineChart_phase env w) ≠ 0 ∧
      (Real.cos (Toolkit.lp37TrigSineChart_phase env w) * (S4_1_2.prodRad env w)⁻¹)^2 = (env "a" * env "c")⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rule19_source, Defined, eval, Interp.real] at hw
    obtain ⟨sn,hu,hv,hp⟩ : Real.sin (Toolkit.lp37TrigSineChart_phase env w) ≠ 0 ∧
        0 ≤ env "a" + env "b" * Real.sin (Toolkit.lp37TrigSineChart_phase env w) ∧
        0 ≤ env "c" + env "d" * Real.sin (Toolkit.lp37TrigSineChart_phase env w) ∧ S4_1_2.prodRad env w ≠ 0 := by
      unfold S4_1_2.prodRad Toolkit.lp37TrigSineChart_phase
      simp only [ne_eq,mul_eq_zero,not_or]
      tauto
    exact ⟨sn,hp,S4_1_2.point g1 ad (Real.sin_sq_add_cos_sq _) (Real.sq_sqrt hu) (Real.sq_sqrt hv) hp⟩
  obtain ⟨sn,pn,cn,_⟩ := domains.self_of_nhds
  have ct : ContinuousAt (fun w => Real.cos (Toolkit.lp37TrigSineChart_phase env w) * (S4_1_2.prodRad env w)⁻¹) t := by
    apply ContinuousAt.mul
    · unfold Toolkit.lp37TrigSineChart_phase; fun_prop
    · apply ContinuousAt.inv₀ _ pn
      unfold S4_1_2.prodRad Toolkit.lp37TrigSineChart_phase; fun_prop
  have eq := S4.locallyConstantOfSquare ct (mul_ne_zero cn (inv_ne_zero pn)) (domains.mono fun _ h => h.2.2.2)
  constructor
  · intro j hj
    simp only [rule19_source, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    filter_upwards [domains] with w hw
    obtain ⟨hs,_,hc,_⟩ := hw
    norm_num [rule19_source,Defined,eval,Interp.real,Toolkit.lp37TrigSineChart_phase] at hs hc ⊢
    tauto
  · intro Φ hΦ
    have dΦ := hΦ r.integrals[0]! (by simp [r,rule19_source])
    norm_num [r,rule19_source,eval,Interp.real] at dΦ
    constructor
    · filter_upwards [source] with w hw
      norm_num [rule19_source,Defined,eval,Interp.real,recEnv] at hw ⊢
      tauto
    · have hC : HasDerivAt (Φ "osrIntegral1") ((Real.sin (Toolkit.lp37TrigSineChart_phase env t))⁻¹ * (Real.cos (Toolkit.lp37TrigSineChart_phase env t))⁻¹) t := by simpa [Toolkit.lp37TrigSineChart_phase,mul_inv_rev] using dΦ
      have h := hC.const_mul (Real.cos (Toolkit.lp37TrigSineChart_phase env t) * (S4_1_2.prodRad env t)⁻¹)
      have hd : (Real.cos (Toolkit.lp37TrigSineChart_phase env t) * (S4_1_2.prodRad env t)⁻¹)*((Real.sin (Toolkit.lp37TrigSineChart_phase env t))⁻¹ * (Real.cos (Toolkit.lp37TrigSineChart_phase env t))⁻¹) = (S4_1_2.prodRad env t)⁻¹ * (Real.sin (Toolkit.lp37TrigSineChart_phase env t))⁻¹ := by field_simp [cn]
      rw [hd] at h
      have feq : eval Interp.real (Function.update env rule19_source.x t) rule19_source.body = (S4_1_2.prodRad env t)⁻¹ * (Real.sin (Toolkit.lp37TrigSineChart_phase env t))⁻¹ := by
        norm_num [rule19_source,eval,Interp.real,S4_1_2.prodRad,Toolkit.lp37TrigSineChart_phase,mul_inv_rev]
        ring
      rw [feq]
      apply h.congr_of_eventuallyEq
      filter_upwards [eq] with w hw
      norm_num [rule19_source,eval,Interp.real,recEnv,S4_1_2.prodRad,Toolkit.lp37TrigSineChart_phase,mul_inv_rev] at hw ⊢
      exact Or.inl hw

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def rule21_sourceNondegenerate : CRule :=
  { Toolkit.rubi_4_1_2_3_r21 with
    id := Toolkit.rubi_4_1_2_3_r21.id ++ "_nondegenerate"
    conditions := Toolkit.rubi_4_1_2_3_r21.conditions ++ [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.stationary, _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.regular] }

theorem rule21_sourceNondegenerate_real : rule21_sourceNondegenerate.Holds .real := by
  intro env guards t source
  have gf := guards _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.stationary (by simp [rule21_sourceNondegenerate])
  have gc := guards _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.regular (by simp [rule21_sourceNondegenerate])
  norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.stationary,_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.regular,Cond.Holds, Defined, eval, Interp.real] at gf gc
  have dom := source.self_of_nhds
  norm_num [rule21_sourceNondegenerate,Toolkit.rubi_4_1_2_3_r21,Defined,eval,Interp.real,gf,Fn.csc] at dom
  have sn : Real.sin (env "e") ≠ 0 := by tauto
  constructor
  · intro j hj
    simp only [rule21_sourceNondegenerate,Toolkit.rubi_4_1_2_3_r21,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    exact Eventually.of_forall fun w => by
      norm_num [rule21_sourceNondegenerate,Toolkit.rubi_4_1_2_3_r21,Defined,eval,Interp.real,gf,sn]
  · intro Φ hΦ
    have dΦ := hΦ rule21_sourceNondegenerate.integrals[0]! (by simp [rule21_sourceNondegenerate,Toolkit.rubi_4_1_2_3_r21])
    norm_num [rule21_sourceNondegenerate,Toolkit.rubi_4_1_2_3_r21,eval,Interp.real,gf] at dΦ
    constructor
    · apply Eventually.of_forall
      intro w
      norm_num [rule21_sourceNondegenerate,Toolkit.rubi_4_1_2_3_r21,Defined,eval,Interp.real,Fn.csc,recEnv,gf,gc,sn]
      tauto
    · let k := Real.sqrt (env "a"+env "b"*Real.sin (env "e")) *
        Real.sqrt (env "c"+env "d"*Real.sin (env "e"))
      have hd := dΦ.const_mul (k * (Real.cos (env "e"))⁻¹)
      have he : k * (Real.cos (env "e"))⁻¹ * Real.cot (env "e") = k * (Real.sin (env "e"))⁻¹ := by
        rw [Real.cot_eq_cos_div_sin]; field_simp [gc,sn]
      rw [he] at hd
      simpa [k,rule21_sourceNondegenerate,Toolkit.rubi_4_1_2_3_r21,eval,Interp.real,recEnv,gf] using hd

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_2_3_r14 with non-degeneracy conditions (numerically checked) -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_3_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 13548
  description := "RUBI 4.1.2.3 #14"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:14" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#14"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rule14_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule14_nondegenerate_complex : rule14_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule14_nondegenerate.conditions rule14_nondegenerate.body rule14_nondegenerate.result rule14_nondegenerate.integrals
  have hm1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Interp.toInt?_cast Interp.complex (-1)
  have hm2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using Interp.toInt?_cast Interp.complex (-2)
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using Interp.toInt?_cast Interp.complex 2
  have hm11 : Interp.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using Interp.toInt?_cast Interp.complex 1
  have hn3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using Interp.toInt?_cast Interp.complex 3
  have hn21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : Interp.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using Interp.toInt?_cast Interp.complex 0
  have hn4 : Interp.complex.toInt? (4 : ℂ) = some 4 := by simpa using Interp.toInt?_cast Interp.complex 4
  have hn5 : Interp.complex.toInt? (5 : ℂ) = some 5 := by simpa using Interp.toInt?_cast Interp.complex 5
  have hn6 : Interp.complex.toInt? (6 : ℂ) = some 6 := by simpa using Interp.toInt?_cast Interp.complex 6
  have hn7 : Interp.complex.toInt? (7 : ℂ) = some 7 := by simpa using Interp.toInt?_cast Interp.complex 7
  have hn8 : Interp.complex.toInt? (8 : ℂ) = some 8 := by simpa using Interp.toInt?_cast Interp.complex 8
  have hmm3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using Interp.toInt?_cast Interp.complex (-3)
  have hmm4 : Interp.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using Interp.toInt?_cast Interp.complex (-4)
  have hmm5 : Interp.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using Interp.toInt?_cast Interp.complex (-5)
  have hmm6 : Interp.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using Interp.toInt?_cast Interp.complex (-6)
  have dln : ∀ z : ℂ, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, Interp.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rule14_nondegenerate.integrals[0]!).2) ((rule14_nondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule14_nondegenerate, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
open OSR.IntegrationNum1
open OSR OSR.Calculus OSR.IntegrationFindings

def rule8_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_3_r8_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0))]
  priority := 13796
  description := "RUBI 4.1.2.3 #8"
  provenance := _root_.OSR.Handoff.ReauthProposals.Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#8"

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem rubi4123r8Nondeg_real : rule8_nondegenerate.Holds .real := by
  refine antiderivRec_lin2_def rule8_nondegenerate.body (rule8_nondegenerate.integrals[0]!).2 (rule8_nondegenerate.integrals[1]!).2 (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have g1 := hc _ (show rule8_nondegenerate.conditions[1]! ∈ rule8_nondegenerate.conditions by simp [rule8_nondegenerate])
  norm_num [rule8_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2, im] at g1
  have g3 := hc _ (show rule8_nondegenerate.conditions[2]! ∈ rule8_nondegenerate.conditions by simp [rule8_nondegenerate])
  norm_num [rule8_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2, im] at g3
  have g4 := hc _ (show rule8_nondegenerate.conditions[3]! ∈ rule8_nondegenerate.conditions by simp [rule8_nondegenerate])
  norm_num [rule8_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2, im] at g4
  have nonneg : ∀ᶠ v in 𝓝 t, 0 ≤ env "a" + env "b"*Real.sin (env "e"+env "f"*v) := by
    filter_upwards [hF] with v hv
    norm_num [rule8_nondegenerate, Defined, eval, Interp.real, im] at hv
    tauto
  have guard : env "f" ≠ 0 ∨ env "a"+env "b"*Real.sin (env "e") ≠ 0 := by tauto
  have pos := Toolkit.sine_radicand_pos g1 guard nonneg
  have hpos : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b"*Real.sin (env "e"+env "f"*v) := by
    have hr : ContinuousAt (fun v : ℝ => env "a" + env "b"*Real.sin (env "e"+env "f"*v)) t := by
      fun_prop
    exact hr.tendsto.eventually (eventually_gt_nhds pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rule8_nondegenerate, Defined, eval, Interp.real, im] at hv ⊢
    tauto
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rule8_nondegenerate, Defined, eval, Interp.real, im] at hv ⊢
    tauto
  · have hd := hF.self_of_nhds
    norm_num [rule8_nondegenerate, Defined, eval, Interp.real, im] at hd
    repeat' casesm* _ ∧ _
    have hroot := (Real.sqrt_pos.2 pos).ne'
    have hsquare := Real.sq_sqrt pos.le
    norm_num [rule8_nondegenerate, eval, Interp.real, im]
    generalize Real.sin (env "e"+env "f"*t) = S at *
    generalize Real.sqrt (env "a"+env "b"*S) = R at *
    have hn : env "c"+S*env "d" ≠ 0 := by rwa [mul_comm S]
    field_simp [*]
    grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rule11_source_real : rule11_source.Holds .real := by
  apply Toolkit.pointwise rule11_source.body (rule11_source.integrals[0]!).2 (rule11_source.integrals[1]!).2 (Toolkit.firstCoeff rule11_source.result) (Toolkit.secondCoeff rule11_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule11_source.conditions[0]! ∈ rule11_source.conditions by simp [rule11_source])
  have g1 := guards _ (show rule11_source.conditions[1]! ∈ rule11_source.conditions by simp [rule11_source])
  normalise [rule11_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "g" * (Real.sin ((env "e" + (env "f" * w))))))
  have sq1 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

theorem rule13_source_real : rule13_source.Holds .real := by
  apply Toolkit.pointwise rule13_source.body (rule13_source.integrals[0]!).2 (rule13_source.integrals[1]!).2 (Toolkit.firstCoeff rule13_source.result) (Toolkit.secondCoeff rule13_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule13_source.conditions[0]! ∈ rule13_source.conditions by simp [rule13_source, rule13_source])
  have g2 := guards _ (show rule13_source.conditions[1]! ∈ rule13_source.conditions by simp [rule13_source])
  normalise [rule13_source, rule13_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

theorem rule20_source_real : rule20_source.Holds .real := by
  apply Toolkit.pointwise rule20_source.body (rule20_source.integrals[0]!).2 (rule20_source.integrals[1]!).2 (Toolkit.firstCoeff rule20_source.result) (Toolkit.secondCoeff rule20_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule20_source.conditions[0]! ∈ rule20_source.conditions by simp [rule20_source, rule20_source])
  normalise [rule20_source, rule20_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  have sq1 := Real.sq_sqrt (x := (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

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
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rule14_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule14_nondegenerate.conditions rule14_nondegenerate.body rule14_nondegenerate.result rule14_nondegenerate.integrals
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
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  refine antiderivRec_lin2 Calc.real _ ((rule14_nondegenerate.integrals[0]!).2) ((rule14_nondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rule14_nondegenerate, Defined, eval, hm1] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule14_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule14_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [rule14_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [Defined, eval, hm1, hc2]
  · simp [Calc.real, droot, Real.sqrt_eq_zero', rule14_nondegenerate, eval, Ok, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rule14_nondegenerate, Defined, eval, hm1]
    simp_all
  · simp [Calc.real, droot, Real.sqrt_eq_zero', rule14_nondegenerate, eval, Ok, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rule14_nondegenerate, Defined, eval, hm1]
    simp_all
  · simp [droot, rule14_nondegenerate, eval, hm1]
    field_simp
    ring1

end

section
open OSR OSR.IntegrationNum1

theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real := by
  show Toolkit.rubi4123r8Nondeg.Holds .real
  exact rubi4123r8Nondeg_real

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ => trig_away_withExt (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.half_sub_not_int (by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 3) rfl)))
    refine ⟨hf₀, fun σ => env "a" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rule24, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.1.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.sum_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_pair x₁ x₃
    rw [s₀, RealRule.sqrt_shift x₁]
    refine ⟨fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_comm (√(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v))), t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      exact s₂.symm
    · skip
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * Real.sin (env "e" + env "f" * v)) ^ env "p" = B at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination (B * M * T) * t - (B * M * T * env "a" * A) * s₂⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_listRule14_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14_listRule14.conditions rule14_listRule14.body
        rule14_listRule14.result rule14_listRule14.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule14_listRule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => H9 (by
      linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) * h)
  have hn2 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by
      linear_combination (I.sin (e + f * x) * (c + d * I.sin (e + f * x))) * h)
  have hn3 : I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root
        (a + b * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H9 (by
      linear_combination (I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2) * h)
  have hn5 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root
        (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero (hn2) (hn4)
  refine ⟨⟨⟨H8, hn3⟩, H8, hn5⟩, ⟨H6, H6⟩, ?_⟩
  have hn6 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule14_listRule14_fractional_real : rule14_listRule14.HoldsF .real :=
    rule14_listRule14_linear Laws.real

theorem rule14_listRule14_fractional_complex : rule14_listRule14.HoldsF .complex :=
    rule14_listRule14_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule23_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.reduction (derivative% rule23) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m,
      env "c" = c, env "d" = d, env "n" = n at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : c + d * I.sin (e + f * x) = a * c * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) * h₁ + I.sin (e + f * x) ^ 2 * h₃ - a * c * L.fn.sq
        (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, hq3, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain rfl : p = (-1) * 2 * (k1 : 𝕜) := by linear_combination hq3
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.sin (e + f * x) ^ (-(2 * k1)) = ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹ := zpow_shift (n :=
      k1) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.sin (e + f * x)) (e := (-1) * 2 * (k1 : 𝕜)) (r := ((I.sin
      (e + f * x) ^ k1) ^ 2)⁻¹) (-(2 * k1)) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hz2 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = I.cos
        (e + f * x) * (-(a ^ 2 * I.cos (e + f * x) * d) / (b * (a + b * I.sin (e + f * x)))) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
          h, zero_mul])
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (a ^ k1) ^ 2 * (I.cos
      (e + f * x) ^ k1) ^ 2 * (b ^ k1)⁻¹ * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ =
          (-1 : 𝕜) * d * a ^ (2 : ℤ) * I.cos (e + f * x) ^ (2 : ℤ) * b ^ (-1 : ℤ) * (a + b * I.sin
          (e + f * x)) ^ (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul a, ← zpow_mul
            (I.cos (e + f * x)), ← zpow_mul b, ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4, hz5])
  have hp3 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hp4 := L.int_pow (v := -(a * d) / b) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * a ^ k1 * d ^ k1 *
      (b ^ k1)⁻¹) k1 (H6)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            show (-1 : ℤ) * k1 = -k1 by ring, hz4])
  have hn2 : I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ ≠ 0 := by
    rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = (I.sin (e + f * x)) / (I.cos
        (e + f * x)) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1)]
    exact div_ne_zero ((L.pow.ne_zero _ _ H9)) (hn1)
  have hp5 := L.int_pow (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := (-1) * 2 * (k1 : 𝕜))
      (r := ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹ * (I.cos (e + f * x) ^ k1) ^ 2) (-(2 * k1)) (hn2)
      (by push_cast; ring) (by
      rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * I.cos (e + f * x) ^
          (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow,
            ← zpow_mul (I.cos (e + f * x)), show (-1 : ℤ) *
            (-(2 * k1)) = 2 * k1 by ring, hz1, hz3])
  have hb1 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ := hz5
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹) 1 (-k1) H10 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨(L.fn.tan_of _ hn1), hp5.1⟩, hp6.1⟩, ⟨hp3.1, hp4.1⟩, ?_⟩
  ring

theorem rule23_fractional_real : rule23.HoldsF .real := rule23_reduction Laws.real

theorem rule23_fractional_complex : rule23.HoldsF .complex := rule23_reduction Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) (W : SineEdge I) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction_near (derivative% rule1) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : 0 ^ 2 - g ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - g ^ 2 = (-1) * g ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero_or 0 g e f x (H3.imp id fun h => by rw [zero_add]; exact mul_ne_zero H2 h) hn1
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) (by linear_combination g * h)
  have hn3 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn2)
  have hn5 : I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne H8 hn3)) (H10)
  refine ⟨⟨⟨H9, H8, (L.root_ne H8 hn3)⟩, H9, H8, hn5⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H8 hn3)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_reduction Laws.real .real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_listRule1_reduction [CharZero 𝕜] (L : Laws I P) (W : SineEdge I) :
    AntiderivRecHoldsF I P "x" rule1_listRule1.conditions rule1_listRule1.body rule1_listRule1.result rule1_listRule1.integrals := by
  refine L.reduction_near (derivative% rule1_listRule1) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule1_listRule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : 0 ^ 2 - g ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - g ^ 2 = (-1) * g ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero_or 0 g e f x (H3.imp id fun h => by rw [zero_add]; exact mul_ne_zero H2 h) hn1
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) (by linear_combination g * h)
  have hn3 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn2)
  have hn5 : I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne H8 hn3)) (H10)
  refine ⟨⟨⟨H9, H8, (L.root_ne H8 hn3)⟩, H9, H8, hn5⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H8 hn3)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule1_listRule1_fractional_real : rule1_listRule1.HoldsF .real := rule1_listRule1_reduction Laws.real .real

theorem rule1_listRule1_fractional_complex : rule1_listRule1.HoldsF .complex := rule1_listRule1_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) (W : SineEdge I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction_near (derivative% rule2) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero_or a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne H11 hn5)) (H12)
  refine ⟨⟨⟨H10, H11, (L.root_ne H11 hn5)⟩, H10, H11, hn7⟩, ⟨H9, H9⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H11 hn5)
  have hs1 := L.root_sq _ H11
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_reduction Laws.real .real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_listRule2_reduction [CharZero 𝕜] (L : Laws I P) (W : SineEdge I) :
    AntiderivRecHoldsF I P "x" rule2_listRule2.conditions rule2_listRule2.body rule2_listRule2.result rule2_listRule2.integrals := by
  refine L.reduction_near (derivative% rule2_listRule2) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule2_listRule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero_or a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne H11 hn5)) (H12)
  refine ⟨⟨⟨H10, H11, (L.root_ne H11 hn5)⟩, H10, H11, hn7⟩, ⟨H9, H9⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H11 hn5)
  have hs1 := L.root_sq _ H11
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_listRule2_fractional_real : rule2_listRule2.HoldsF .real := rule2_listRule2_reduction Laws.real .real

theorem rule2_listRule2_fractional_complex : rule2_listRule2.HoldsF .complex := rule2_listRule2_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) (W : SineEdge I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction_near (derivative% rule9) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hn1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : 0 ^ 2 - g ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - g ^ 2 = (-1) * g ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn3 : I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero_or 0 g e f x (H3.imp id fun h => by rw [zero_add]; exact mul_ne_zero H2 h) hn2
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination g * h)
  have hn4 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn3)
  have hn5 : I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne H8 hn4))
  have hn6 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H10 (by linear_combination I.root (a + b * I.sin (e + f * x)) 2 * h)
  have hn7 : I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne H8 hn4)) (hn6)
  refine ⟨⟨⟨⟨H8, H9⟩, hn5⟩, H9, H8, hn7⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H8 hn4)
  have hn8 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * c + -1 * (-(b * X1) + X3 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_reduction Laws.real .real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_source_reduction [CharZero 𝕜] (L : Laws I P) (W : SineEdge I) :
    AntiderivRecHoldsF I P "x" rule6_source.conditions rule6_source.body rule6_source.result rule6_source.integrals := by
  refine L.reduction_near (derivative% rule6_source) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule6_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "c" = c, env "d" = d at *
  obtain ⟨H2, H6, H7, H8⟩ := hc
  obtain ⟨H10, H11, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero_or a b e f x H6 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn7 := L.of_root_ne H11 hn6
  have hn8 : I.sin (e + f * x) ≠ 0 := fun h => hn7 (by linear_combination g * h)
  have hn10 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H7) (hn8)
  have hn11 : I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne H10 hn5)) ((L.root_ne H11 hn10))
  have hn12 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H12 (by linear_combination I.root (g * I.sin (e + f * x)) 2 * h)
  have hn13 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne H10 hn5)) (hn12)
  refine ⟨⟨⟨⟨H11, H10⟩, hn11⟩, H11, H10, hn13⟩, ⟨H8, mul_ne_zero (H8) (H7)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H10 hn5)
  have hx2 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H11 hn10)
  have hn14 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn12 (by linear_combination h)
  have hs1 := L.root_sq _ H10
  have hs2 := L.root_sq _ H11
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (g * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule6_source_fractional_real : rule6_source.HoldsF .real := rule6_source_reduction Laws.real .real

theorem rule6_source_fractional_complex : rule6_source.HoldsF .complex := rule6_source_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule12_source_reduction [CharZero 𝕜] (L : Laws I P) (W : SineEdge I) :
    AntiderivRecHoldsF I P "x" rule12_source.conditions rule12_source.body rule12_source.result rule12_source.integrals := by
  refine L.reduction_near (derivative% rule12_source) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule12_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H5, H8⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero_or a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) * h)
  have hn7 := L.of_root_ne H10 hn6
  have hn8 : I.sin (e + f * x) ≠ 0 := fun h => hn7 (by linear_combination g * h)
  have hn10 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H4) (hn8)
  have hn11 : I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne H11 hn5)) ((L.root_ne H10 hn10))
  have hn12 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H12 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2) * h)
  have hn13 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne H11 hn5)) (hn12)
  refine ⟨⟨⟨⟨H10, H11⟩, hn11⟩, H10, H11, hn13⟩, ⟨H8, mul_ne_zero (H8) (H4)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H11 hn5)
  have hx2 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H10 hn10)
  have hn14 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn12 (by linear_combination h)
  have hs1 := L.root_sq _ H10
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule12_source_fractional_real : rule12_source.HoldsF .real := rule12_source_reduction Laws.real .real

theorem rule12_source_fractional_complex : rule12_source.HoldsF .complex := rule12_source_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule22_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22_source.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) rule22_source.body)
      rule22_source.result rule22_source.integrals := by
  refine L.reduction (derivative% rule22_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule22_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hn2 : I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (H10) ((L.root_ne H9 H7))
  refine ⟨⟨⟨H8, H9, (L.root_ne H9 H7)⟩, H8, H9, hn2⟩, ?_⟩
  have hx1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H9 H7)
  have hs1 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : c = -(d * X1) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(d * X1) + X3 ^ 2) + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

/-- The zeros of `c + d sin (e + f x)` are isolated, unless this is 0 for all `x`. -/
theorem rule22_source_isolated (C : FunCalc I) :
    ExcludedIsolatedF I P "x" rule22_source.conditions rule22_source.body rule22_source.excluded := by
  intro env hcs t _ e he
  obtain rfl := List.mem_singleton.1 he
  have h1 := hcs _ (List.mem_of_getElem? (i := 0) rfl)
  have h2 := hcs _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, true_and, Int.cast_zero, ne_eq] at h1 h2
  have h : ∀ᶠ v in 𝓝[≠] t, env "c" + env "d" * I.sin (env "e" + env "f" * v) ≠ 0 := by
    by_cases hd : env "d" = 0
    · exact .of_forall fun v => by rw [hd, zero_mul, add_zero]; tauto
    by_cases hf : env "f" = 0
    · exact .of_forall fun v => by rw [hf, zero_mul, add_zero]; tauto
    exact C.sine_sum_isolated _ _ hd hf t
  refine h.mono fun v hv => ⟨by simp [DefinedF], ?_⟩
  simpa [evalF] using hv

theorem rule22_source_v2fractional_real : CRule.HoldsFX rule22_source.heads rule22_source .real :=
  ⟨by simp [Supported, rule22_source.heads], fun E _ => ⟨rule22_source_isolated (FunCalc.realWith E),
    (rule22_source_reduction (Laws.realWith E)).away_one _⟩⟩

theorem rule22_source_v2fractional_complex : CRule.HoldsFX rule22_source.heads rule22_source .complex :=
  ⟨by simp [Supported, rule22_source.heads], fun E _ => ⟨rule22_source_isolated (FunCalc.complexWith E),
    (rule22_source_reduction (Laws.complexWith E)).away_one _⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13_source.conditions rule13_source.body rule13_source.result rule13_source.integrals := by
  refine L.reduction (derivative% rule13_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H5⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination (I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2) * h)
  have hn2 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) * h)
  have hn4 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H8 (by linear_combination (I.sin (e + f * x) * (c + d * I.sin (e + f * x))) * h)
  have hn5 : I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn3) (hn4)
  refine ⟨⟨⟨H7, hn2⟩, H7, hn5⟩, ⟨mul_ne_zero (H5) (H1), mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hs1 := L.root_sq _ H7
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : b * c + -1 * (-(b * X1) + X2 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule13_source_fractional_real : rule13_source.HoldsF .real := rule13_source_reduction Laws.real

theorem rule13_source_fractional_complex : rule13_source.HoldsF .complex := rule13_source_reduction Laws.complex

theorem rule17_source_reduction [CharZero 𝕜] (L : Laws I P) (W : SineEdge I) :
    AntiderivRecHoldsF I P "x" rule17_source.conditions rule17_source.body rule17_source.result rule17_source.integrals := by
  refine L.reduction_near (derivative% rule17_source) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule17_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H6⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero_or a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination I.sin (e + f * x) * h)
  have hn7 : I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne H8 hn5)) (hn6)
  have hn8 : I.sin (e + f * x) ≠ 0 := fun h => H10 (by linear_combination I.root (c + d * I.sin (e + f * x)) 2 * h)
  have hn9 : I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn8) ((L.root_ne H8 hn5))
  refine ⟨⟨⟨⟨H8, H9⟩, hn7⟩, H9, H8, hn9⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H8 hn5)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * X1) + X3 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rule17_source_fractional_real : rule17_source.HoldsF .real := rule17_source_reduction Laws.real .real

theorem rule17_source_fractional_complex : rule17_source.HoldsF .complex := rule17_source_reduction Laws.complex .complex

theorem rule20_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20_source.conditions rule20_source.body rule20_source.result rule20_source.integrals := by
  refine L.reduction (derivative% rule20_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule20_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have H3 := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by linear_combination (I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2) * h)
  have hn2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by linear_combination (I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2) * h)
  have hn3 : I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => H9 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2) * h)
  have hn5 : I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn4) (hn2)
  refine ⟨⟨⟨⟨H7, H8⟩, hn3⟩, H7, H8, hn5⟩, ⟨H3, H3⟩, ?_⟩
  have hs1 := L.root_sq _ H7
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp

theorem rule20_source_fractional_real : rule20_source.HoldsF .real := rule20_source_reduction Laws.real

theorem rule20_source_fractional_complex : rule20_source.HoldsF .complex := rule20_source_reduction Laws.complex

theorem rule7_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7_source.conditions rule7_source.body rule7_source.result rule7_source.integrals := by
  refine L.reduction (derivative% rule7_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have H5 := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination I.sin (e + f * x) * h)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H7, hn1⟩, H7, hn4⟩, ⟨H5, H5⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule7_source_fractional_real : rule7_source.HoldsF .real := rule7_source_reduction Laws.real

theorem rule7_source_fractional_complex : rule7_source.HoldsF .complex := rule7_source_reduction Laws.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule7_source_real : rule7_source.Holds .real := by
  intro env guards t source
  have hc : env "c" ≠ 0 := by
    have g := guards (.ne (.var "c") (.int 0)) (by simp [rule7_source])
    simpa [Cond.Holds, Defined, eval] using g
  have i1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  let u (w : ℝ) := Real.sin (env "e" + env "f" * w)
  let q (w : ℝ) := env "a" + env "b"*u w
  let v (w : ℝ) := env "c" + env "d"*u w
  have near : ∀ᶠ w in 𝓝 t, 0 ≤ q w ∧ u w ≠ 0 ∧ v w ≠ 0 := by
    normalise [rule7_source, rule7_source, Defined, eval, Interp.real, i1, i2] at source
    exact source.1.and (source.2.1.and source.2.2)
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro j hj
    simp only [rule7_source,rule7_source, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    all_goals
      filter_upwards [near] with w hw
      normalise [rule7_source,rule7_source, Defined, eval, Interp.real, i1, i2]
    · exact ⟨hw.1,hw.2.1⟩
    · exact ⟨hw.1,hw.2.2⟩
  · have s1 := slopes _ (show rule7_source.integrals[0]! ∈ rule7_source.integrals by simp [rule7_source,rule7_source])
    have s2 := slopes _ (show rule7_source.integrals[1]! ∈ rule7_source.integrals by simp [rule7_source,rule7_source])
    normalise [rule7_source, rule7_source, Defined, eval, Interp.real, i1, i2] at s1 s2
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · normalise [rule7_source, rule7_source, Defined, eval, Interp.real, recEnv, hc, i1, i2]
    · normalise [rule7_source, rule7_source, Defined, eval, Interp.real, recEnv, i1, i2]
      have ht := near.self_of_nhds
      convert (s1.const_mul (env "c")⁻¹).add (s2.const_mul (-env "d"*(env "c")⁻¹)) using 1
      · funext y
        dsimp
        ring
      · change Real.sqrt (q t)*((v t)⁻¹*(u t)⁻¹) = _
        change _ = (env "c")⁻¹*(Real.sqrt (q t)*(u t)⁻¹) +
          (-env "d"*(env "c")⁻¹)*(Real.sqrt (q t)*(v t)⁻¹)
        field_simp [hc, ht.2.1, ht.2.2]
        dsimp [v]
        ring



end

end OSR.Rubi.S4_1_2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_2_3.rule14_listRule14_complex : OSR.Rubi.S4_1_2_3.rule14_listRule14.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_3.rule14_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_3.rule14_listRule14, OSR.Rubi.S4_1_2_3.rule14_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_3.rule14_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_3.rule14_listRule14_real : OSR.Rubi.S4_1_2_3.rule14_listRule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_3.rule14_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_3.rule14_listRule14, OSR.Rubi.S4_1_2_3.rule14_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_3.rule14_nondegenerate_real

theorem OSR.Rubi.S4_1_2_3.rule8_real : OSR.Rubi.S4_1_2_3.rule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_3.rule8_nondegenerate) rfl [(.or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0)))]
    (by simp [OSR.Rubi.S4_1_2_3.rule8, OSR.Rubi.S4_1_2_3.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_3.rule8])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_3.rule8])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_3.rule8])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_2_3.rule8])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_3.rule8])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_3.rule8_nondegenerate_real

