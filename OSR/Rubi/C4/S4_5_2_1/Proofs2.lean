module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_5.Lemmas
public import OSR.Rubi.C4.S4_5_2_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Secant
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.ConstantAngle

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_2_1

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- The squared numerator and squared denominator are proportional by a parameter-only factor. -/
theorem chart {a b c d si co u v : ℝ} (det : b*c + -(a*d) ≠ 0)
    (ab : a^2 + -(b^2) = 0) (cd : c^2 + -(d^2) = 0)
    (circle : si^2+co^2=1) (hs : si ≠ 0)
    (hu : u^2=a+b*si⁻¹) (hv : v^2=c+d*si⁻¹) (hn : u*v ≠ 0) :
    co*si⁻¹ ≠ 0 ∧ (co*si⁻¹*(u*v)⁻¹)^2 = (-a*c)⁻¹ := by
  have ac : a*c + b*d = 0 := by
    apply (mul_eq_zero.mp (show (b*c + -(a*d))*(a*c+b*d) = 0 by grobner)).resolve_left det
  have ad : a*d + b*c = 0 := by
    apply (mul_eq_zero.mp (show (b*c + -(a*d))*(a*d+b*c) = 0 by grobner)).resolve_left det
  have key : (u*v)^2 = (-a*c)*(co*si⁻¹)^2 := by
    rw [mul_pow,hu,hv]
    field_simp [hs]
    grobner
  have pn : (u*v)^2 ≠ 0 := pow_ne_zero _ hn
  rw [key] at pn
  have nk : -a*c ≠ 0 := left_ne_zero_of_mul pn
  have nt : co*si⁻¹ ≠ 0 := by intro hz; simp [hz] at pn
  refine ⟨nt, ?_⟩
  rw [mul_pow, inv_pow, key, mul_inv_rev]
  have ha : a ≠ 0 := by intro hz; simp [hz] at nk
  have hc : c ≠ 0 := right_ne_zero_of_mul nk
  have hco : co ≠ 0 := left_ne_zero_of_mul nt
  field_simp [hc,ha,hco,hs]

noncomputable def prodRad (env : String → ℝ) (w : ℝ) :=
  Real.sqrt (env "a" + env "b" * (Real.sin (Toolkit.lp37TrigChart_phase env w))⁻¹) *
  Real.sqrt (env "c" + env "d" * (Real.sin (Toolkit.lp37TrigChart_phase env w))⁻¹)

noncomputable def cotan (env : String → ℝ) (w : ℝ) :=
  Real.cos (Toolkit.lp37TrigChart_phase env w) * (Real.sin (Toolkit.lp37TrigChart_phase env w))⁻¹

theorem rule36_source_real : rule36_source.Holds .real := by
  let r := rule36_source
  intro env guards t source
  have g0 := guards _ (show r.conditions[0]! ∈ r.conditions by simp [r, rule36_source])
  have g1 := guards _ (show r.conditions[1]! ∈ r.conditions by simp [r, rule36_source])
  have g2 := guards _ (show r.conditions[2]! ∈ r.conditions by simp [r, rule36_source])
  norm_num [r, rule36_source, Cond.Holds, Defined, eval, Interp.real] at g0 g1 g2
  have domains : ∀ᶠ w in 𝓝 t, Real.sin (Toolkit.lp37TrigChart_phase env w) ≠ 0 ∧ prodRad env w ≠ 0 ∧
      cotan env w ≠ 0 ∧ (cotan env w * (prodRad env w)⁻¹)^2 = (-env "a" * env "c")⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rule36_source, Defined, eval, Interp.real, Fn.csc] at hw
    obtain ⟨hn, hu, hv, hp⟩ : Real.sin (Toolkit.lp37TrigChart_phase env w) ≠ 0 ∧
        0 ≤ env "a" + env "b" * (Real.sin (Toolkit.lp37TrigChart_phase env w))⁻¹ ∧
        0 ≤ env "c" + env "d" * (Real.sin (Toolkit.lp37TrigChart_phase env w))⁻¹ ∧ prodRad env w ≠ 0 := by
      unfold prodRad Toolkit.lp37TrigChart_phase
      simp only [ne_eq, mul_eq_zero, not_or]
      tauto
    exact ⟨hn,hp,chart g0 g1 g2 (Real.sin_sq_add_cos_sq _) hn (Real.sq_sqrt hu) (Real.sq_sqrt hv) hp⟩
  obtain ⟨sn,rn,cn,_⟩ := domains.self_of_nhds
  have ct : ContinuousAt (fun w => cotan env w * (prodRad env w)⁻¹) t := by
    apply ContinuousAt.mul
    · unfold cotan
      apply ContinuousAt.mul
      · unfold Toolkit.lp37TrigChart_phase; fun_prop
      · exact (show ContinuousAt (fun w : ℝ => Real.sin (Toolkit.lp37TrigChart_phase env w)) t by unfold Toolkit.lp37TrigChart_phase; fun_prop).inv₀ sn
    · apply ContinuousAt.inv₀ _ rn
      unfold prodRad
      have cs : ContinuousAt (fun w => (Real.sin (Toolkit.lp37TrigChart_phase env w))⁻¹) t := by
        exact (show ContinuousAt (fun w : ℝ => Real.sin (Toolkit.lp37TrigChart_phase env w)) t by unfold Toolkit.lp37TrigChart_phase; fun_prop).inv₀ sn
      fun_prop
  have eq := S4.locallyConstantOfSquare ct (mul_ne_zero cn (inv_ne_zero rn)) (domains.mono fun _ h => h.2.2.2)
  constructor
  · intro j hj
    simp only [rule36_source, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    filter_upwards [domains] with w hw
    have hcn := hw.2.2.1
    have hsn := hw.1
    norm_num [rule36_source, Defined, eval, Interp.real, Real.cot_eq_cos_div_sin, div_eq_mul_inv, Toolkit.lp37TrigChart_phase,cotan] at hcn hsn ⊢
    tauto
  · intro Φ hΦ
    have dΦ := hΦ r.integrals[0]! (by simp [r,rule36_source])
    norm_num [r,rule36_source,eval,Interp.real, Real.cot_eq_cos_div_sin, div_eq_mul_inv] at dΦ
    have dC : HasDerivAt (Φ "osrIntegral1") (cotan env t)⁻¹ t := by
      simpa [cotan,Toolkit.lp37TrigChart_phase,mul_inv_rev] using dΦ
    constructor
    · filter_upwards [source] with w hw
      norm_num [rule36_source, Defined, eval, Interp.real, Fn.csc, recEnv] at hw ⊢
      tauto
    · have eqd : cotan env t * (prodRad env t)⁻¹ * (cotan env t)⁻¹ = (prodRad env t)⁻¹ := by field_simp [cn]
      have h := dC.const_mul (cotan env t * (prodRad env t)⁻¹)
      rw [eqd] at h
      have feq : eval Interp.real (Function.update env rule36_source.x t) rule36_source.body = (prodRad env t)⁻¹ := by
        norm_num [rule36_source,eval,Interp.real,Fn.csc,prodRad,Toolkit.lp37TrigChart_phase,mul_inv_rev]
      rw [feq]
      apply h.congr_of_eventuallyEq
      filter_upwards [eq] with w hw
      norm_num [rule36_source, eval, Interp.real, Fn.csc, Real.cot_eq_cos_div_sin,
          div_eq_mul_inv, recEnv, prodRad, cotan, Toolkit.lp37TrigChart_phase, mul_inv_rev] at hw ⊢
      exact Or.inl hw

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- `S4_5_2_1.rule30_source`, stated through its shared definition. -/
def rule30_source : CRule := { Toolkit.rubi_4_5_2_1_r29 with
  conditions := OSR.Toolkit.rubi_4_5_2_1_r29.conditions ++
    [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rule32_source_real : rule32_source.Holds .real := by
  apply Toolkit.pointwise rule32_source.body (rule32_source.integrals[0]!).2 (rule32_source.integrals[1]!).2 (Toolkit.firstCoeff rule32_source.result) (Toolkit.secondCoeff rule32_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule32_source.conditions[0]! ∈ rule32_source.conditions by simp [rule32_source])
  have g1 := guards _ (show rule32_source.conditions[1]! ∈ rule32_source.conditions by simp [rule32_source])
  have g2 := guards _ (show rule32_source.conditions[2]! ∈ rule32_source.conditions by simp [rule32_source])
  clear guards
  norm_num [rule32_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc] at g0 g1 g2 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (c + d * s) ^ 2 = c + d * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (c + d * s) = u at *
  generalize Real.sqrt (a + b * s) = v at *
  have hc : c ≠ 0 := by
    intro hz
    subst c
    simp_all
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def rule30_sourceNondegenerate : CRule :=
  { Toolkit.rubi_4_5_2_1_r29 with
    id := Toolkit.rubi_4_5_2_1_r29.id ++ "_nondegenerate"
    conditions := Toolkit.rubi_4_5_2_1_r29.conditions ++ [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.stationary, _root_.OSR.Handoff.Lp37TrigStationary.Helpers.regular] }

theorem rule30_sourceNondegenerate_real : rule30_sourceNondegenerate.Holds .real := by
  intro env guards t source
  have gf := guards _root_.OSR.Handoff.Lp37TrigStationary.Helpers.stationary (by simp [rule30_sourceNondegenerate])
  have gc := guards _root_.OSR.Handoff.Lp37TrigStationary.Helpers.regular (by simp [rule30_sourceNondegenerate])
  norm_num [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.stationary,_root_.OSR.Handoff.Lp37TrigStationary.Helpers.regular,Cond.Holds, Defined, eval, Interp.real] at gf gc
  have dom := source.self_of_nhds
  norm_num [rule30_sourceNondegenerate,Toolkit.rubi_4_5_2_1_r29,Defined,eval,Interp.real,gf,Fn.csc] at dom
  have sn : Real.sin (env "e") ≠ 0 := by tauto
  have ct : Real.cot (env "e") ≠ 0 := by rw [Real.cot_eq_cos_div_sin]; exact div_ne_zero gc sn
  constructor
  · intro j hj
    simp only [rule30_sourceNondegenerate,Toolkit.rubi_4_5_2_1_r29,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    exact Eventually.of_forall fun w => by
      norm_num [rule30_sourceNondegenerate,Toolkit.rubi_4_5_2_1_r29,Defined,eval,Interp.real,gf,sn]
  · intro Φ hΦ
    have dΦ := hΦ rule30_sourceNondegenerate.integrals[0]! (by simp [rule30_sourceNondegenerate,Toolkit.rubi_4_5_2_1_r29])
    norm_num [rule30_sourceNondegenerate,Toolkit.rubi_4_5_2_1_r29,eval,Interp.real,gf] at dΦ
    constructor
    · apply Eventually.of_forall
      intro w
      norm_num [rule30_sourceNondegenerate,Toolkit.rubi_4_5_2_1_r29,Defined,eval,Interp.real,Fn.csc,recEnv,gf,ct,sn]
      tauto
    · let k := Real.sqrt (env "a"+env "b"*(Real.sin (env "e"))⁻¹) *
        Real.sqrt (env "c"+env "d"*(Real.sin (env "e"))⁻¹)
      have hd := dΦ.const_mul (k * (Real.cot (env "e"))⁻¹)
      have he : k * (Real.cot (env "e"))⁻¹ * Real.cot (env "e") = k := by field_simp [ct]
      rw [he] at hd
      simpa [k,rule30_sourceNondegenerate,Toolkit.rubi_4_5_2_1_r29,eval,Interp.real,Fn.csc,recEnv,gf] using hd

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi_4_5_2_1_r39_real : Toolkit.rubi_4_5_2_1_r39.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env guards w hw
  have gm := guards _ (show Toolkit.rubi_4_5_2_1_r39.conditions[1]! ∈ Toolkit.rubi_4_5_2_1_r39.conditions by simp [Toolkit.rubi_4_5_2_1_r39])
  have gn := guards _ (show Toolkit.rubi_4_5_2_1_r39.conditions[2]! ∈ Toolkit.rubi_4_5_2_1_r39.conditions by simp [Toolkit.rubi_4_5_2_1_r39])
  normalise [Toolkit.rubi_4_5_2_1_r39,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨i,hi⟩ := gm
  obtain ⟨j,hj⟩ := gn
  have hsum : intValue? (env "m"+env "n" : ℝ) = some (i+j) := (intValue?_eq _ _).mpr (by rw [(intValue?_eq _ _).mp hi,(intValue?_eq _ _).mp hj]; push_cast; rfl)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  normalise [Toolkit.rubi_4_5_2_1_r39,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,hi,hj,hsum,im] at hw ⊢
  have hs : Real.sin (env "e"+env "f"*w) ≠ 0 := by tauto
  have snz := mul_ne_zero (zpow_ne_zero i hs) (zpow_ne_zero j hs)
  have factor (a b : ℝ) := Toolkit.sourceCosecant_split a b _ hs
  simp only [factor, div_ne_zero_iff,div_zpow,zpow_add₀ hs] at hw ⊢
  constructor
  · tauto
  · ring

end

section
open Calculus

def rule40_source : CRule := { Toolkit.rubi_4_5_2_1_r39 with
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "c")) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "a")) (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v
    "m")), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.ge (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z (-2))), (.ge (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_v "n")))] }

end

section
open OSR OSR.Calculus

/-- The effective bounds entry retains the recovered entry's guard prefix and
adds an upper bound on the sum of the exponents. -/
theorem rule40_source_real : rule40_source.Holds .real := by
  intro env guards
  apply rubi_4_5_2_1_r39_real env
  intro guard member
  apply guards guard
  change guard ∈ Toolkit.rubi_4_5_2_1_r39.conditions ++ [_]
  exact List.mem_append_left _ member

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_2_1_r28 with non-degeneracy conditions (numerically checked) -/
def rule29_nondegenerate : CRule where
  id := "integration.rubi_4_5_2_1_r28_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 13770
  description := "RUBI 4.5.2.1 #28"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:28" "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#28"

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option maxHeartbeats 3000000 in
/-- RUBI rule29_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule29_nondegenerate_real : rule29_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule29_nondegenerate.conditions rule29_nondegenerate.body rule29_nondegenerate.result rule29_nondegenerate.integrals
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
  refine antiderivRec_lin2 Calc.real _ ((rule29_nondegenerate.integrals[0]!).2) ((rule29_nondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, dcsc, fcsc, drootD, hiv2, Real.sqrt_eq_zero', rule29_nondegenerate, Defined, eval,
      hm1] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule29_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule29_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [rule29_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [Defined, eval, hm1, hc2]
  · simp [Calc.real, droot, fcsc, Real.sqrt_eq_zero', rule29_nondegenerate, eval, Ok, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, dcsc, fcsc, drootD, hiv2, Real.sqrt_eq_zero', rule29_nondegenerate, Defined, eval, hm1]
    simp_all
  · simp [Calc.real, droot, fcsc, Real.sqrt_eq_zero', rule29_nondegenerate, eval, Ok, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, dcsc, fcsc, drootD, hiv2, Real.sqrt_eq_zero', rule29_nondegenerate, Defined, eval, hm1]
    simp_all
  · simp [droot, fcsc, rule29_nondegenerate, eval, hm1]
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.2.1 #43: rewriting as the same integral. -/
theorem rubi4521r43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions
      rule44.body rule44.result
      rule44.integrals := by
  intro env _ t hF
  simp [rule44, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule44_fractional_real : rule44.HoldsF .real :=
  rubi4521r43_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule44_fractional_complex : rule44.HoldsF .complex :=
  rubi4521r43_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.5.2.1 #44: pulling the integer power through. -/
theorem rubi4521r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule45.conditions
      rule45.body rule45.result
      rule45.integrals := by
  intro env hcs t hF
  simp [rule45, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 := by
    intro x c0
    exact c0
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.cos (e + f * x) = (a + b * I.fn .sec (e + f * x)) * I.cos (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  have e2 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      d * I.cos (e + f * x) = d * (I.fn .sec (e + f * x))⁻¹ := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h2, h5] with x c0 h2x h5x
      first
        | (rw [e2 x c0]; exact K.defined_of_eq ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t c0]
  rw [e2 t c0]
  rw [K.pow_eq ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .sec (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .sec (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rule45_fractional_real : rule45.HoldsF .real :=
  rubi4521r44_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule45_fractional_complex : rule45.HoldsF .complex :=
  rubi4521r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.2.1 #45: pulling the integer power through. -/
theorem rubi4521r45_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule46.conditions
      rule46.body rule46.result
      rule46.integrals := by
  intro env hcs t hF
  simp [rule46, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d * I.sin (e + f * x) = d * (I.fn .csc (e + f * x))⁻¹ := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h5] with x s0 h2x h5x
      first
        | (rw [e2 x s0]; exact K.defined_of_eq ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .csc (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rule46_fractional_real : rule46.HoldsF .real :=
  rubi4521r45_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule46_fractional_complex : rule46.HoldsF .complex :=
  rubi4521r45_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  replace H10 := H10.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H10 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H10
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn2 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H12 (by linear_combination h)
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) = I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (c + I.fn .csc (e + f * x) * d) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H10))) (hn2)
  refine ⟨⟨⟨H11, ⟨H11, hr1⟩, (L.root_ne hr1 (L.pow.ne_zero _ _ H10))⟩, H11, ⟨⟨H11, hr1⟩, H11⟩,
      hn3⟩, ⟨mul_ne_zero (H7) (H8), mul_ne_zero (H7) (H8)⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
  have hs1 := L.root_sq _ hr1
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_linear Laws.real

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_linear Laws.complex

theorem rule29_listRule28_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29_listRule28.conditions rule29_listRule28.body
        rule29_listRule28.result rule29_listRule28.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule29_listRule28, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hn1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H11 (by
      linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  refine ⟨⟨⟨⟨H10, H9⟩, hn1⟩, H10, ⟨⟨H10, H9⟩, H10⟩, H11⟩, ⟨H6, H6⟩, ?_⟩
  have hn3 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H11 (by
      linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn4 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule29_listRule28_fractional_real : rule29_listRule28.HoldsF .real :=
    rule29_listRule28_linear Laws.real

theorem rule29_listRule28_fractional_complex : rule29_listRule28.HoldsF .complex :=
    rule29_listRule28_linear Laws.complex

theorem rule38_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  replace H11 := H11.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H11 (by push_cast; ring)
  have hp1 := L.half_pow (v := c + d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) 1 H11
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H12 ⊢
  refine ⟨⟨⟨⟨H10, H9⟩, ⟨H10, hr1⟩, (L.root_ne hr1 (L.pow.ne_zero _ _ H11))⟩, ⟨H10, H10, H9⟩, ⟨H10,
      Or.inr hp1.1⟩, H12⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H11))
  have hx2 : c + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_linear Laws.real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_linear Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28_source.conditions rule28_source.body rule28_source.result rule28_source.integrals := by
  refine L.reduction (derivative% rule28_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H5⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  have hn3 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H10 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn4 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H9, ⟨H9, H8⟩, hn1⟩, ⟨H9, H9, H8⟩, H9, hn4⟩, ⟨mul_ne_zero (H5) (H1), mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hs1 := L.root_sq _ H8
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : b * c + -1 * (-(b * X1) + X2 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule28_source_fractional_real : rule28_source.HoldsF .real := rule28_source_reduction Laws.real

theorem rule28_source_fractional_complex : rule28_source.HoldsF .complex := rule28_source_reduction Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule31_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31_source.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) rule31_source.body)
      rule31_source.result rule31_source.integrals := by
  refine L.reduction (derivative% rule31_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule31_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩ := hF
  refine ⟨⟨⟨⟨H11, H10⟩, ⟨H11, H12⟩, (L.root_ne H12 H8)⟩, ⟨H11, H11, H10⟩, ⟨H11, H12⟩, (L.root_ne H12 H8)⟩, ?_⟩
  have hx1 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne H12 H8)
  have hs1 := L.root_sq _ H12
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : c = -(X1 * d) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(X1 * d) + X3 ^ 2) + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

/-- The zeros of `c + d csc (e + f x)` are isolated, unless this is 0 for all `x`. -/
theorem rule31_source_isolated (C : FunCalc I) :
    ExcludedIsolatedF I P "x" rule31_source.conditions rule31_source.body rule31_source.excluded := by
  intro env hcs t hF e he
  obtain rfl := List.mem_singleton.1 he
  have h1 := hcs _ (List.mem_of_getElem? (i := 0) rfl)
  have h2 := hcs _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [CondF, DefinedF, evalF, true_and, Int.cast_zero, ne_eq] at h1 h2
  have hs : ∀ᶠ v in 𝓝[≠] t, I.fnDefined .csc (env "e" + env "f" * v) :=
    (hF.mono fun v hv => by
      simp [rule31_source, DefinedF, evalF] at hv; tauto).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ v in 𝓝[≠] t, env "c" + env "d" * I.fn .csc (env "e" + env "f" * v) ≠ 0 := by
    by_cases hd : env "d" = 0
    · exact .of_forall fun v => by rw [hd, zero_mul, add_zero]; tauto
    by_cases hf : env "f" = 0
    · exact .of_forall fun v => by rw [hf, zero_mul, add_zero]; tauto
    by_cases hc : env "c" = 0
    · filter_upwards [hs] with v hv
      rw [hc, zero_add]
      exact mul_ne_zero hd (C.csc_ne_zero hv)
    filter_upwards [C.sine_sum_isolated (env "d") (env "e") hc hf t, C.sin_isolated (env "e") hf t]
      with v hv hv'
    exact C.csc_sum_of_sine hv' hv
  filter_upwards [h, hs] with v hv hv'
  exact ⟨by simpa [DefinedF, evalF] using hv', by simpa [evalF] using hv⟩

theorem rule31_source_v2fractional_real : CRule.HoldsFX rule31_source.heads rule31_source .real :=
  ⟨by simp [Supported, rule31_source.heads], fun E _ => ⟨rule31_source_isolated (FunCalc.realWith E),
    (rule31_source_reduction (Laws.realWith E)).away_one _⟩⟩

theorem rule31_source_v2fractional_complex : CRule.HoldsFX rule31_source.heads rule31_source .complex :=
  ⟨by simp [Supported, rule31_source.heads], fun E _ => ⟨rule31_source_isolated (FunCalc.complexWith E),
    (rule31_source_reduction (Laws.complexWith E)).away_one _⟩⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule37_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37_source.conditions rule37_source.body rule37_source.result rule37_source.integrals := by
  refine L.reduction (derivative% rule37_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have H2 := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11⟩ := hF
  have hn1 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  refine ⟨⟨⟨⟨H9, H8⟩, ⟨H9, H10⟩, hn1⟩, H9, ⟨⟨H9, H8⟩, H9, H10⟩, H11⟩, ⟨H2, H2⟩, ?_⟩
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (c + d * I.fn .csc (e + f * x)) 2 * h)
  have hs1 := L.root_sq _ H8
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rule37_source_fractional_real : rule37_source.HoldsF .real := rule37_source_reduction Laws.real

theorem rule37_source_fractional_complex : rule37_source.HoldsF .complex := rule37_source_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule34_source_reduction [CharZero 𝕜] (L : Laws I P) (W2 : CosecantEdge I) :
    AntiderivRecHoldsF I P "x" rule34_source.conditions rule34_source.body rule34_source.result rule34_source.integrals := by
  refine L.reduction_near (derivative% rule34_source) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule34_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H6⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hn1 := L.of_root_ne H11 H12
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero_or L.fn a b e f x H5 hn4 (L.fn.csc_ne _ H8)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn6 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn8 : I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne H9 hn6)) (H12)
  refine ⟨⟨⟨⟨H10, H11⟩, ⟨H10, H9⟩, (L.root_ne H9 hn6)⟩, H10, ⟨⟨H10, H9⟩, H10, H11⟩, hn8⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne H9 hn6)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(X1 * d) + X3 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rule34_source_fractional_real : rule34_source.HoldsF .real := rule34_source_reduction Laws.real .real

theorem rule34_source_fractional_complex : rule34_source.HoldsF .complex := rule34_source_reduction Laws.complex .complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem rule34_source_real : rule34_source.Holds .real := by
  apply Toolkit.holds_of_two_local_residuals rule34_source.body (rule34_source.integrals[0]!).2 (rule34_source.integrals[1]!).2 (Toolkit.firstCoeff rule34_source.result) (Toolkit.secondCoeff rule34_source.result) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show rule34_source.conditions[0]! ∈ rule34_source.conditions by simp [rule34_source])
  have g2 := guards _ (show rule34_source.conditions[2]! ∈ rule34_source.conditions by simp [rule34_source])
  have g3 := guards _ (show rule34_source.conditions[1]! ∈ rule34_source.conditions by simp [rule34_source])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rule34_source, Defined, eval, Interp.real,Fn.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rule34_source, rule34_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc, _root_.OSR.Handoff.Lp37TrigRepairs.Helpers.extra] at g1 g2 g3 hw ⊢
  try casesm* _ ∧ _
  have hp := S4_5.radical_pos g1 g3 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  have sv := Real.sq_sqrt (show 0 ≤ c + d*s by assumption)
  generalize Real.sqrt (c + d*s) = v at *
  have hc : c ≠ 0 := g2
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)



end

end OSR.Rubi.S4_5_2_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_5_2_1.rule29_listRule28_real : OSR.Rubi.S4_5_2_1.rule29_listRule28.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_2_1.rule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_2_1.rule29_listRule28, OSR.Rubi.S4_5_2_1.rule29_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_2_1.rule29_nondegenerate_real

