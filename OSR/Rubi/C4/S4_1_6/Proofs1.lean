module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_6.Lemmas
public import OSR.Rubi.C4.S4_1_6.Lemmas.CosineSineSum
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.C4.S4_1_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.BranchCutOpenMap
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.EllipticPiFactor
public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_6

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S6_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S4_1_6.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rule27_nondegenerate : CRule :=
  { rule27 with
    id := rule27.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))))) (.int 0)] ++ [slopeGuard,transverse] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- A zero logarithm coefficient still requires a positive argument in the real interpreter. -/
theorem rule27_nondegenerate_counterexample_real : ¬ rule27_nondegenerate.Holds .real := by
  apply Toolkit.badRec rule27_nondegenerate rfl sample 0
  · intro j hj
    simp only [rule27_nondegenerate,rule27,List.mem_singleton] at hj
    subst j
    rfl
  · norm_num [rule27_nondegenerate,rule27,slopeGuard,transverse, sample, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards with w
    have hc := Real.cos_le_one w
    have nz : -2 + Real.cos w ≠ 0 := by linarith
    norm_num [rule27_nondegenerate,rule27,slopeGuard,transverse, sample, Cond.Holds, Defined, eval, Interp.real,nz]
  · intro Φ
    norm_num [rule27_nondegenerate,rule27,slopeGuard,transverse, sample, Cond.Holds, Defined, eval, Interp.real,recEnv]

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
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule27_nondegenerate_complex : rule27_nondegenerate.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show rule27.conditions[0]! ∈ rule27_nondegenerate.conditions by simp [rule27_nondegenerate,rule27])
  have he := guards slopeGuard (by simp [rule27_nondegenerate])
  have hg := guards transverse (by simp [rule27_nondegenerate])
  normalise [rule27_nondegenerate,rule27,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v] at g0 he hg
  let D (z : ℂ) := env "a"+env "b"*Complex.cos (env "d"+env "e"*z)+env "c"*Complex.sin (env "d"+env "e"*z)
  let N := env "b"^2+env "c"^2
  let P := env "b"*env "B"+env "c"*env "C"
  let K := (env "A"*N - env "a"*P)*N⁻¹
  have dom : ∀ᶠ z in 𝓝 t, D z ≠ 0 := by
    filter_upwards [source] with z hz
    normalise [rule27_nondegenerate,rule27,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v,D] at hz ⊢
    exact hz
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rule27_nondegenerate,rule27,List.mem_singleton] at hi
    subst i
    filter_upwards [dom] with z hz
    normalise [Defined,eval,Interp.complex,D] at hz ⊢
    exact hz
  · filter_upwards [dom] with z hz
    normalise [rule27_nondegenerate,rule27,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v,recEnv,D,g0,he] at hz ⊢
    exact hz
  · have prim := slopes ("I1",rule27.integrals[0]!.2) (by simp [rule27_nondegenerate,rule27])
    normalise [rule27_nondegenerate,rule27,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v] at prim
    have du := ((hasDerivAt_id' t).const_mul P).mul_const N⁻¹
    have deriv := du.add (prim.const_mul K)
    have hD := dom.self_of_nhds
    normalise [rule27_nondegenerate,rule27,transverse,transverse22,slopeGuard,Cond.Holds,Defined,eval,Interp.complex,_root_.OSR.Handoff.SourceLogProjection.Helpers.add,_root_.OSR.Handoff.SourceLogProjection.Helpers.mul,_root_.OSR.Handoff.SourceLogProjection.Helpers.v,recEnv, hg]
    convert deriv using 1
    dsimp [K,P,N,D] at *
    generalize hc : Complex.cos (env "d"+env "e"*t) = C at *
    generalize hs : Complex.sin (env "d"+env "e"*t) = S at *
    generalize hd : env "a"+env "b"*C+env "c"*S = Q at hD ⊢
    generalize hn : env "b"^2+env "c"^2 = NN at g0 ⊢
    field_simp [g0,he,hD]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_6_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "e") (.var "n")) (.int 0)]
  priority := 12905
  description := "RUBI 4.1.6 #2"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:2" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#2"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (Trig4Proofs.leftTerm rule2_nondegenerate.result) (rule2_nondegenerate.integrals[0]!.2) (Trig4Proofs.lastCoefficient rule2_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule2_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have u0 : Interp.real.toInt? ((env "n" + -1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : Interp.real.toInt? (((env "n" + -1) + (-1))) = some (n - 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0 : ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1 : ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2 : ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3 : ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4 : ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have g1 := hcs (.gt (.var "n") (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (0 : ℤ) < n := by
    change (0 : ℝ) < env "n" at g1
    rw [en] at g1
    exact_mod_cast g1
  have g2 := hcs (.ne (.app2 .mul (.var "e") (.var "n")) (.int 0)) (by simp [rule2_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have hdom := hF.self_of_nhds
  trigSimp [rule2_nondegenerate, Defined, Ok, Trig4Proofs.leftTerm, Trig4Proofs.lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domn : n < 0 → (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negn8 : (n - 1) < 0 → (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn8 : (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ 0 ≤ (n - 1) := by
    by_cases h : (n - 1) < 0
    · exact Or.inl (negn8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn8 posn8
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, Trig4Proofs.leftTerm, Trig4Proofs.lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, Trig4Proofs.leftTerm, Trig4Proofs.lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, Trig4Proofs.leftTerm, Trig4Proofs.lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, Trig4Proofs.leftTerm, Trig4Proofs.lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rule2_nondegenerate, Defined, Ok, Trig4Proofs.leftTerm, Trig4Proofs.lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rule2_nondegenerate, Defined, Ok, Trig4Proofs.leftTerm, Trig4Proofs.lastCoefficient, eval, Expr.varList, hn, u0, u1, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, d]
    have trig : (Interp.real.sin ((env "d" + (env "e" * t))))^2 + (Interp.real.cos ((env "d" + (env "e" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have weightedn7 := Trig4Proofs.consecutive_deriv (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) (n - 2)
    simp only [show (n - 2) + 1 = (n - 1) by omega] at weightedn7
    push_cast at weightedn7
    rw [← en] at weightedn7
    have scaledn7 := Trig4Proofs.consecutive_mul (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) (n - 2)
    simp only [show (n - 2) + 1 = (n - 1) by omega] at scaledn7
    have stepn8 : (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t))))))^n = (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t))))))^(n - 1)*(((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) := by
      have ix : (n - 1) + 1 = n := by omega
      have ok : (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) ≠ 0 ∨ (n - 1) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using Trig4Proofs.consecutive (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t)))))) (n - 1) ok
    simp only [stepn8] at *
    generalize (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t))))))^(n - 2) = N7 at weightedn7 scaledn7 ⊢
    generalize (((env "a" + (env "b" * Interp.real.cos ((env "d" + (env "e" * t))))) + (env "c" * Interp.real.sin ((env "d" + (env "e" * t))))))^(n - 1) = N8 at weightedn7 scaledn7 ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_6_r14 with non-degeneracy conditions (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "n") (.int 2))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "n") (.int 2))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)]
  priority := 12816
  description := "RUBI 4.1.6 #14"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:14" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#14"

/-- integration.rubi_4_1_6_r5 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r5_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0)]
  priority := 13046
  description := "RUBI 4.1.6 #5"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:5" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#5"

/-- integration.rubi_4_1_6_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_4_1_6_r9_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "e") (.var "n")) (.int 0)]
  priority := 12906
  description := "RUBI 4.1.6 #9"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:9" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#9"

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

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule20_nondegenerate.conditions rule20_nondegenerate.body
    rule20_nondegenerate.result rule20_nondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule20_nondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule20_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rule20_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule20_nondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule20_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule20_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule20_nondegenerate, Defined, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * (env "n" + 1)) +
        ((((-1) * env "b") * (env "n" + 2)) * Real.cos ((env "d" + (env "e" * t))))) +
        ((((-1) * env "c") * (env "n" + 2)) * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule20_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule20_nondegenerate.result) =
            fun w => ((((((-1) * env "c") * Real.cos ((env "d" + (env "e" * w)))) +
            (env "b" * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rule20_nondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule20_nondegenerate.body =
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule20_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "c"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2 - env "c"^2) * hP
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "b"^3*env "e"*P*((m : ℤ) : ℝ) - C*env "b"^3*env "e"*P -
          C*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) - C*env "b"*env "c"^2*env "e"*P -
          env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℝ) - env "a"*env "b"^2*env "e"*P -
          env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) - env "a"*env "c"^2*env "e"*P -
          env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℝ) - env "b"^2*env "c"*env "e"*P*S -
          env "c"^3*env "e"*P*S*((m : ℤ) : ℝ) - env "c"^3*env "e"*P*S) * hP

theorem rule20_nondegenerate_complex : rule20_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule20_nondegenerate.conditions rule20_nondegenerate.body
    rule20_nondegenerate.result rule20_nondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule20_nondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule20_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rule20_nondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule20_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule20_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule20_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule20_nondegenerate, Defined, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * (env "n" + 1)) +
        ((((-1) * env "b") * (env "n" + 2)) * Complex.cos ((env "d" + (env "e" * t))))) +
        ((((-1) * env "c") * (env "n" + 2)) * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule20_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule20_nondegenerate.result) =
            fun w => ((((((-1) * env "c") * Complex.cos ((env "d" + (env "e" * w)))) +
            (env "b" * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rule20_nondegenerate, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule20_nondegenerate.body =
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule20_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "c"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2 - env "c"^2) * hP
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "b"^3*env "e"*P*((m : ℤ) : ℂ) - C*env "b"^3*env "e"*P -
          C*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) - C*env "b"*env "c"^2*env "e"*P -
          env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℂ) - env "a"*env "b"^2*env "e"*P -
          env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) - env "a"*env "c"^2*env "e"*P -
          env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℂ) - env "b"^2*env "c"*env "e"*P*S -
          env "c"^3*env "e"*P*S*((m : ℤ) : ℂ) - env "c"^3*env "e"*P*S) * hP

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result rule5_nondegenerate.integrals
  intro env hc t hF
  have hr0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0)) (by simp [rule5_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : (2 * env "n") + 1 ≠ 0 := by
    have h := hc2
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule5_nondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emm1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule5_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one] at h hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emm1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule5_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule5_nondegenerate.result) =
            fun w => ((((env "c" * Real.cos ((env "d" + (env "e" * w)))) +
            (((-1) * env "b") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * ((2 * env "n") + 1)))⁻¹) +
            ((env "n" + 1) * ((env "a" * ((2 * env "n") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule5_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule5_nondegenerate.body =
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule5_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "b"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * ((2 * env "n") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb1 (by omega)
    · have hdmm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      have hdn0 : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn2_2c (by linear_combination (1) * h0)
      field_simp
      linear_combination (env "b"^2*env "e"*Pm*((m : ℤ) : ℝ) +
          env "c"^2*env "e"*Pm*((m : ℤ) : ℝ)) * hP + (-env "e"*Pm*((m : ℤ) : ℝ)) * hr0

set_option maxHeartbeats 1000000 in
theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result rule5_nondegenerate.integrals
  intro env hc t hF
  have hr0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0)) (by simp [rule5_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : (2 * env "n") + 1 ≠ 0 := by
    have h := hc2
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule5_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, emm1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule5_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn2_0 hn2_1 hn2_2 ⊢
    tauto
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, emm1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule5_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule5_nondegenerate.result) =
            fun w => ((((env "c" * Complex.cos ((env "d" + (env "e" * w)))) +
            (((-1) * env "b") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * ((2 * env "n") + 1)))⁻¹) +
            ((env "n" + 1) * ((env "a" * ((2 * env "n") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule5_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule5_nondegenerate.body =
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule5_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "b"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * ((2 * env "n") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2_2c : (2 * ((m : ℤ) : ℂ)) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb1 (by omega)
    · have hdmm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = Pm
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      have hdn0 : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := fun h0 => hn2_2c (by linear_combination (1) * h0)
      field_simp
      linear_combination (env "b"^2*env "e"*Pm*((m : ℤ) : ℂ) +
          env "c"^2*env "e"*Pm*((m : ℤ) : ℂ)) * hP + (-env "e"*Pm*((m : ℤ) : ℂ)) * hr0

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
    rule9_nondegenerate.result rule9_nondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule9_nondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule9_nondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.var "e") (.var "n")) (.int 0)) (by simp [rule9_nondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "n" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rule9_nondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule9_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emmm2, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule9_nondegenerate, Defined, eval, recEnv, Interp.real, emmm1, Toolkit.intValue_real_neg_one] at h hn0 hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "n" * (env "a") ^ 2) +
        ((env "n" + (-1)) * ((env "b") ^ 2 + (env "c") ^ 2))) +
        (((env "a" * env "b") * ((2 * env "n") + (-1))) * Real.cos ((env "d" + (env "e" * t))))) +
        (((env "a" * env "c") * ((2 * env "n") + (-1))) * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emmm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule9_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule9_nondegenerate.result) =
            fun w => ((((-1) *
            ((env "c" * Real.cos ((env "d" + (env "e" * w)))) +
            (((-1) * env "b") * Real.sin ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m - 1)) *
            ((env "e" * env "n"))⁻¹) + (1 * (env "n")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule9_nondegenerate, eval, recEnv, Interp.real, emmm1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule9_nondegenerate.body =
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule9_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "b"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "e" * env "n"))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn2_1c : ((m : ℤ) : ℝ) ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn2_1c
    · have hdmm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 4 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) = Pm
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "e"*Pm*((m : ℤ) : ℝ) + env "b"^2*env "e"*Pm -
          env "c"^2*env "e"*Pm*((m : ℤ) : ℝ) + env "c"^2*env "e"*Pm) * hP

set_option maxHeartbeats 1000000 in
theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
    rule9_nondegenerate.result rule9_nondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule9_nondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rule9_nondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.var "e") (.var "n")) (.int 0)) (by simp [rule9_nondegenerate])
  have hn2_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "n" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule9_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, emmm2, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule9_nondegenerate, Defined, eval, recEnv, Interp.complex, emmm1,
        Toolkit.intValue_complex_neg_one] at h hn0 hn2_0 hn2_1 ⊢
    try tauto
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "n" * (env "a") ^ 2) +
        ((env "n" + (-1)) * ((env "b") ^ 2 + (env "c") ^ 2))) +
        (((env "a" * env "b") * ((2 * env "n") + (-1))) *
        Complex.cos ((env "d" + (env "e" * t))))) +
        (((env "a" * env "c") * ((2 * env "n") + (-1))) *
        Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, emmm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule9_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule9_nondegenerate.result) =
            fun w => ((((-1) *
            ((env "c" * Complex.cos ((env "d" + (env "e" * w)))) +
            (((-1) * env "b") * Complex.sin ((env "d" + (env "e" * w)))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m - 1)) *
            ((env "e" * env "n"))⁻¹) + (1 * (env "n")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule9_nondegenerate, eval, recEnv, Interp.complex, emmm1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule9_nondegenerate.body =
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rule9_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "b"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "e" * env "n"))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn2_1c : ((m : ℤ) : ℂ) ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn2_1c
    · have hdmm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 4 := by
        have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 2) = Pm
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "e"*Pm*((m : ℤ) : ℂ) + env "b"^2*env "e"*Pm -
          env "c"^2*env "e"*Pm*((m : ℤ) : ℂ) + env "c"^2*env "e"*Pm) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.6 #14: raising `n` by 1. -/
theorem rubi416r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body rule20_nondegenerate.result
      rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hd1.self_of_nhds ((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  rubi416r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  rubi416r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.6 #5: raising `n` by 1. -/
theorem rubi416r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body rule5_nondegenerate.result
      rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((chain (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hb1.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : 2 * n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi416r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi416r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.6 #9: lowering `n` by 2. -/
theorem rubi416r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd2.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-2)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 2 := by
    rw [K.pow_shift hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W3 at *
  have hsc3 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi416r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  rubi416r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.6 #2: lowering `n` by 1. -/
theorem rubi416r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result
      rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((chain (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((chain (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_shift hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi416r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi416r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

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

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := 3 * 2⁻¹)
      (r := I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 * (a + b * I.cos
      (d + e * x) + c * I.sin (d + e * x))) 1 H6
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H7 ⊢
  have hn1 : a ^ 2 - b ^ 2 - c ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : e * (a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2) * I.root (a + b * I.cos (d + e * x) + c * I.sin
      (d + e * x)) 2 ≠ 0 := by
    rw [show e * (a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2) * I.root (a + b * I.cos (d + e * x) + c * I.sin
        (d + e * x)) 2 = e * I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 *
        (a ^ 2 - b ^ 2 - c ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6)))) (hn1)
  refine ⟨hr1, ⟨⟨⟨hr1, hn2⟩, H1⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  refine eq_of_relation (((-1) * 2 * b ^ 2 - c ^ 2) / (I.root (a + b * I.cos
      (d + e * x) + c * I.sin (d + e * x)) 2 * (a + b * I.cos (d + e * x) + c * I.sin
      (d + e * x)) * (a ^ 2 - b ^ 2 - c ^ 2))) (L.fn.cos_sq_eq (d + e * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation ((1) / (I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 *
      (a ^ 2 - b ^ 2 - c ^ 2))) hs1 ?_
  refine eq_of_relation ((b ^ 2) / (I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 *
      (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (a ^ 2 - b ^ 2 - c ^ 2)))
      (L.fn.cos_sq_eq (d + e * x)) ?_
  have hx1 : I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 ≠ 0 := (L.root_ne hr1
      (L.pow.ne_zero _ _ H6))
  have hx2 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a ^ 2 - b ^ 2 - c ^ 2 = a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 by ring]
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize I.root (a + b * X1 + c * X2) 2 = X3 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `a = d = 0`, `b = c = e = B = 1`, `C = -1`, with `A` as given. -/
def atPi {𝕜 : Type} [NontriviallyNormedField 𝕜] (A : 𝕜) (s : String) : 𝕜 :=
  if s = "A" then A else if s = "C" then -1 else if s = "a" ∨ s = "d" then 0 else 1

theorem atPi_near_real : ∀ᶠ v : ℝ in 𝓝 Real.pi, Real.cos v + Real.sin v ≠ 0 :=
  (by fun_prop : ContinuousAt (fun v : ℝ => Real.cos v + Real.sin v) Real.pi).eventually_ne (by simp)

theorem atPi_near_complex : ∀ᶠ v : ℂ in 𝓝 (Real.pi : ℂ), Complex.cos v + Complex.sin v ≠ 0 :=
  (by fun_prop : ContinuousAt (fun v : ℂ => Complex.cos v + Complex.sin v) (Real.pi : ℂ)).eventually_ne
    (by simp)

/-- A multiple of `ln(cos x + sin x)` jumps at `x = π`, where `cos x + sin x = -1`. -/
theorem atPi_jump {f : ℂ → ℂ} {k : ℂ} (hk : k ≠ 0) (hf : ContinuousAt f (Real.pi : ℂ)) :
    ¬ ContinuousAt (fun v => f v + k * Complex.log (Complex.cos v + Complex.sin v)) (Real.pi : ℂ) := by
  intro h
  have hs := (Complex.hasStrictDerivAt_cos (Real.pi : ℂ)).fun_add (Complex.hasStrictDerivAt_sin (Real.pi : ℂ))
  refine OSR.Rubi.S1_1_1_1.cut_of_open_argument hs (by simp) (by simp) (by simp) ?_
  refine ((h.sub hf).const_mul k⁻¹).congr (.of_forall fun v => ?_)
  simp only [Pi.sub_apply, add_sub_cancel_left]
  field_simp

/-- counterexample: at a = d = 0, b = c = e = B = 1, C = -1, A = 0, x = π, cos x + sin x = -1, so the
logarithm has no value. -/
theorem rule24_counterexample_real : ¬ rule24.Holds .real := by
  refine not_antiderivHoldsUnder (atPi 0) Real.pi ?_ (atPi_near_real.mono fun v hv => ?_) ?_
  · norm_num [rule24, atPi, Cond.Holds, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]
  · simpa [rule24, atPi, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · norm_num [rule24, atPi, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at a = d = 0, b = c = e = 1, C = -1, A = 0, x = π, cos x + sin x = -1, so the
logarithm has no value. -/
theorem rule25_counterexample_real : ¬ rule25.Holds .real := by
  refine not_antiderivHoldsUnder (atPi 0) Real.pi ?_ (atPi_near_real.mono fun v hv => ?_) ?_
  · norm_num [rule25, atPi, Cond.Holds, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]
  · simpa [rule25, atPi, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · norm_num [rule25, atPi, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at a = d = 0, b = c = e = B = 1, A = 0, x = π, cos x + sin x = -1, so the logarithm
has no value. -/
theorem rule26_counterexample_real : ¬ rule26.Holds .real := by
  refine not_antiderivHoldsUnder (atPi 0) Real.pi ?_ (atPi_near_real.mono fun v hv => ?_) ?_
  · norm_num [rule26, atPi, Cond.Holds, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]
  · simpa [rule26, atPi, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · norm_num [rule26, atPi, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at a = d = 0, b = c = e = B = 1, C = -1, A = 1, x = π, cos x + sin x = -1, so the
logarithm has no value. -/
theorem rule27_counterexample_real : ¬ rule27.Holds .real := by
  intro h
  have h1 := (h (atPi 1) (by
    norm_num [rule27, atPi, Cond.Holds, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real])
    Real.pi (atPi_near_real.mono fun v hv => by
      simpa [rule27, atPi, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real] using hv)).2
    (fun _ v => -1 * v) (fun i hi => by
      obtain rfl := List.mem_singleton.1 hi
      refine ((hasDerivAt_id' Real.pi).const_mul (-1)).congr_deriv ?_
      dsimp only [rule27]
      norm_num [atPi, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real])
  have h2 := h1.1.self_of_nhds
  norm_num [rule27, atPi, Defined, eval, recEnv, Interp.real, intValue?_neg_one_real, intValue?_two_real] at h2

/-- counterexample: at a = d = 0, b = c = e = B = 1, C = -1, A = 0, x = π, the result jumps, because
cos x + sin x = -1 is on the branch cut of the logarithm. -/
theorem rule24_counterexample_complex : ¬ rule24.Holds .complex := by
  intro h
  have h1 := (h (atPi 0) (by
    norm_num [rule24, atPi, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex])
    Real.pi (atPi_near_complex.mono fun v hv => by
      simpa [rule24, atPi, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv)).2.continuousAt
  refine atPi_jump (k := 1) (f := fun _ => 0) (by norm_num) (by fun_prop) (h1.congr (.of_forall fun v => ?_))
  norm_num [rule24, atPi, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex]
  ring

/-- counterexample: at a = d = 0, b = c = e = 1, C = -1, A = 0, x = π, the result jumps, because
cos x + sin x = -1 is on the branch cut of the logarithm. -/
theorem rule25_counterexample_complex : ¬ rule25.Holds .complex := by
  intro h
  have h1 := (h (atPi 0) (by
    norm_num [rule25, atPi, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex])
    Real.pi (atPi_near_complex.mono fun v hv => by
      simpa [rule25, atPi, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv)).2.continuousAt
  refine atPi_jump (k := 2⁻¹) (f := fun v => -v * 2⁻¹) (by norm_num) (by fun_prop) (h1.congr (.of_forall fun v => ?_))
  norm_num [rule25, atPi, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex]
  ring

/-- counterexample: at a = d = 0, b = c = e = B = 1, A = 0, x = π, the result jumps, because
cos x + sin x = -1 is on the branch cut of the logarithm. -/
theorem rule26_counterexample_complex : ¬ rule26.Holds .complex := by
  intro h
  have h1 := (h (atPi 0) (by
    norm_num [rule26, atPi, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex])
    Real.pi (atPi_near_complex.mono fun v hv => by
      simpa [rule26, atPi, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv)).2.continuousAt
  refine atPi_jump (k := 2⁻¹) (f := fun v => v * 2⁻¹) (by norm_num) (by fun_prop) (h1.congr (.of_forall fun v => ?_))
  norm_num [rule26, atPi, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex]
  ring

/-- counterexample: at a = d = 0, b = c = e = B = 1, C = -1, A = 1, x = π, the result jumps, because
cos x + sin x = -1 is on the branch cut of the logarithm. -/
theorem rule27_counterexample_complex : ¬ rule27.Holds .complex := by
  intro h
  have h1 := ((h (atPi 1) (by
    norm_num [rule27, atPi, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex])
    Real.pi (atPi_near_complex.mono fun v hv => by
      simpa [rule27, atPi, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv)).2
    (fun _ v => -1 * v) (fun i hi => by
      obtain rfl := List.mem_singleton.1 hi
      refine ((hasDerivAt_id' (Real.pi : ℂ)).const_mul (-1)).congr_deriv ?_
      dsimp only [rule27]
      norm_num [atPi, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex])).2.continuousAt
  refine atPi_jump (k := 1) (f := fun v => -v) (by norm_num) (by fun_prop) (h1.congr (.of_forall fun v => ?_))
  norm_num [rule27, atPi, eval, recEnv, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex]
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `a = 5`, `b = 3`, `c = 4`, `d = 0`, `e = 1`. -/
def pythagorean {𝕜 : Type} [NontriviallyNormedField 𝕜] (s : String) : 𝕜 :=
  if s = "a" then 5 else if s = "b" then 3 else if s = "c" then 4 else if s = "d" then 0 else 1

theorem cos_near : Real.cos (Real.arccos (3 / 5)) = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)

theorem sin_near : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem ccos_near : Complex.cos (Real.arccos (3 / 5) : ℝ) = 3 / 5 := by
  rw [← Complex.ofReal_cos, cos_near]; norm_num

theorem csin_near : Complex.sin (Real.arccos (3 / 5) : ℝ) = 4 / 5 := by
  rw [← Complex.ofReal_sin, sin_near]; norm_num

/-- counterexample: at a = 5, b = 3, c = 4, d = 0, e = 1, x = arccos(3/5), the integrand is 1/10, but the
result divides by 4 cos x - 3 sin x = 0. -/
theorem rule3_counterexample_real : ¬ rule3.Holds .real := by
  have h0 : ∀ᶠ v : ℝ in 𝓝 (Real.arccos (3 / 5)), 5 + 3 * Real.cos v + 4 * Real.sin v ≠ 0 :=
    (by fun_prop : ContinuousAt (fun v : ℝ => 5 + 3 * Real.cos v + 4 * Real.sin v) _).eventually_ne
      (by rw [cos_near, sin_near]; norm_num)
  refine not_antiderivHoldsUnder pythagorean (Real.arccos (3 / 5)) ?_ (h0.mono fun v hv => ?_) ?_
  · norm_num [rule3, pythagorean, Cond.Holds, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]
  · simpa [rule3, pythagorean, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · norm_num [rule3, pythagorean, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real, cos_near, sin_near]

/-- counterexample: at a = 5, b = 3, c = 4, d = 0, e = 1, x = arccos(3/5), the integrand is 1/10, but the
result divides by 4 cos x - 3 sin x = 0. -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  have h0 : ∀ᶠ v : ℂ in 𝓝 ((Real.arccos (3 / 5) : ℝ) : ℂ), 5 + 3 * Complex.cos v + 4 * Complex.sin v ≠ 0 :=
    (by fun_prop : ContinuousAt (fun v : ℂ => 5 + 3 * Complex.cos v + 4 * Complex.sin v) _).eventually_ne
      (by rw [ccos_near, csin_near]; norm_num)
  refine not_antiderivHoldsUnder pythagorean ((Real.arccos (3 / 5) : ℝ) : ℂ) ?_ (h0.mono fun v hv => ?_) ?_
  · norm_num [rule3, pythagorean, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex]
  · simpa [rule3, pythagorean, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · norm_num [rule3, pythagorean, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex,
      ccos_near, csin_near, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- counterexample: at a = 5, b = 3, c = 4, d = 0, e = 1, x = arccos(3/5) + π, the integrand is √0 = 0,
but the result divides by it. -/
theorem rule1_counterexample_real : ¬ rule1.Holds .real := by
  refine not_antiderivHoldsUnder pythagorean (Real.arccos (3 / 5) + Real.pi) ?_ (.of_forall fun v => ?_) ?_
  · norm_num [rule1, pythagorean, Cond.Holds, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real]
  · have h : 0 ≤ 5 + 3 * Real.cos v + 4 * Real.sin v := by
      nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (4 * Real.cos v - 3 * Real.sin v)]
    simpa [rule1, pythagorean, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real] using h
  · norm_num [rule1, pythagorean, Defined, eval, Interp.real, intValue?_neg_one_real, intValue?_two_real, cos_near, sin_near,
      Real.cos_add_pi, Real.sin_add_pi]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `a + b cos θ + c sin θ` is off the branch cut at `t`, and not `0`, where its root has a value near `t`. -/
theorem cosine_add_sine_slit {a b c d e t : ℂ} (hb : b ≠ 0) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) ∈ Complex.slitPlane ∨
      a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) = 0) :
    a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ∈ Complex.slitPlane :=
  (varies_cosine_add_sine (E := Ext.none) (b := a) (a := b) (c := c) (d := d) (.inl hb) he).slit
    (.of_forall fun v => by
      change DifferentiableAt ℂ (fun v => a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) v
      fun_prop) h

/-- A root off the branch cut is not `0`. -/
theorem sqrt_ne {u : ℂ} (h : u ∈ Complex.slitPlane) : FnC.sqrt u ≠ 0 := by
  have h1 := Laws.complex.root_ne (u := u) (by simpa [Interp.complex, intValue?_two_complex] using Or.inl h)
    (Complex.slitPlane_ne_zero h)
  simpa [Interp.complex] using h1

/-- Over ℂ the integrand has no value near a zero of `a + b cos θ + c sin θ`, so the result has one. -/
theorem rule1_complex : rule1.Holds .complex := by
  intro env hc t hF
  simp [rule1, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex, -eventually_and] at hc hF ⊢
  obtain ⟨h1, -, b0, e0, c0⟩ := hc
  have h2 := hF.eventually_nhds.mono fun v hv => cosine_add_sine_slit b0 e0 hv
  refine ⟨h2.mono fun v hv => ⟨.inl hv, e0, sqrt_ne hv⟩, ?_⟩
  have h3 := h2.self_of_nhds
  have h4 := hasDerivAt_root_form (a := env "a") (b := env "b") (c := env "c") (d := env "d") (t := t)
    Laws.complex InvCalc.complex e0 (by linear_combination h1)
    (by simpa [Interp.complex, intValue?_two_complex] using Or.inl h3) (Complex.slitPlane_ne_zero h3)
  simp only [Interp.complex] at h4
  refine h4.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [mul_inv]
  ring

/-- Where `b² + c² = 0`, `T = b cos θ + c sin θ` is not `0`, and `b T'/(c e) = T`. -/
theorem isotropic_sum {b c d e t : ℂ} (h : b ^ 2 + c ^ 2 = 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (e0 : e ≠ 0) :
    b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ≠ 0 ∧
      HasDerivAt (fun v => b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v))
        ((b * (e⁻¹ * c⁻¹))⁻¹ * (b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))) t := by
  have h1 := Complex.sin_sq_add_cos_sq (d + e * t)
  refine ⟨fun h2 => pow_ne_zero 2 b0 ?_, ?_⟩
  · linear_combination (b * Complex.cos (d + e * t) - c * Complex.sin (d + e * t)) * h2 - b ^ 2 * h1 +
      Complex.sin (d + e * t) ^ 2 * h
  · have h3 := hasDerivAt_cosine_add_sine (a := 0) (b := b) (c := c) (d := d) (e := e) (t := t) FunCalc.complex
    simp only [zero_add] at h3
    refine h3.congr_deriv ?_
    change e * (c * Complex.cos (d + e * t) + -1 * b * Complex.sin (d + e * t)) = _
    field_simp
    linear_combination -Complex.sin (d + e * t) * h

/-- The residual integrand of `rule6` and `rule16` has a value around `T(t)`. -/
theorem isotropic_near {a b c d e t : ℂ} (h : b ^ 2 + c ^ 2 = 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (e0 : e ≠ 0)
    (hs : a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ∈ Complex.slitPlane) :
    ∀ᶠ u in 𝓝 (b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t)), a + u ∈ Complex.slitPlane ∧ u ≠ 0 := by
  refine ((by fun_prop : ContinuousAt (fun u : ℂ => a + u) _).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds ?_)).and (eventually_ne_nhds (isotropic_sum h b0 c0 e0).1)
  simpa only [add_assoc] using hs

/-- Where the root has a value near `t`, `a + T(t)` is off the branch cut, so the residual integrand has a
value around `T(t)`. -/
theorem rule6_complex : rule6.Holds .complex := by
  intro env hc t hF
  simp [rule6, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex, substAt, substEnv, List.lookup, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  refine ⟨(isotropic_near h b0 c0 e0 (cosine_add_sine_slit b0 e0 hF)).mono fun u hu => ⟨.inl hu.1, hu.2⟩,
    fun Φ hΦ => ⟨⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := isotropic_sum (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  rw [← add_assoc]
  field_simp

theorem rule16_complex : rule16.Holds .complex := by
  intro env hc t hF
  simp [rule16, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex, substAt, substEnv, List.lookup, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  have hs := cosine_add_sine_slit b0 e0 (hF.mono fun v hv => hv.1)
  refine ⟨(isotropic_near h b0 c0 e0 hs).mono fun u hu => ⟨.inl hu.1, hu.2, sqrt_ne hu.1⟩,
    fun Φ hΦ => ⟨⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := isotropic_sum (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  have h3 := sqrt_ne hs
  rw [← add_assoc]
  field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The branch cut of `ln(a + b cos θ + c sin θ)` is thin. -/
theorem log_thin {E : Ext ℂ} {cs : List Cond} {F : Expr} (hb : .ne (.var "b") (.int 0) ∈ cs) (he : .ne (.var "e") (.int 0) ∈ cs) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))] :=
  cutThin_of_varies fun env hc t _ e' he' => by
    obtain rfl := List.mem_singleton.1 he'
    have b0 : env "b" ≠ 0 := by simpa [CondF, DefinedF, evalF] using hc _ hb
    have e0 : env "e" ≠ 0 := by simpa [CondF, DefinedF, evalF] using hc _ he
    have L := Laws.complexWith E
    refine ⟨.of_forall fun v => (L.read _ _).2.2 (by simp [Dom]), ?_⟩
    have h := varies_cosine_add_sine (E := E) (b := env "a") (a := env "b") (c := env "c") (d := env "d") (t := t) (.inl b0) e0
    refine h.congr (fun v => ?_)
    rw [(L.read _ _).1]
    simp [val]

/-- `rule24` over ℝ with a change: `ln|a + b cos θ + c sin θ|` for `ln(a + b cos θ + c sin θ)`. Without it:
the integrand has a value where a + b cos θ + c sin θ < 0, but the logarithm has none there. -/
def rule24_corrected : CRule := {rule24 with
  id := rule24.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1)))))}

/-- The heads `rule24_corrected` uses. -/
def rule24_corrected.heads : List OSR.HeadSem := []

/-- `rule24` over ℂ with a change: the points where a + b cos θ + c sin θ is a real number ≤ 0 are left
out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rule24_off_cut_nondegenerate : CRule := {rule24 with
  id := rule24.id ++ "_off_cut_nondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rule24_off_cut_nondegenerate` uses. -/
def rule24_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule24_corrected_v2fractional_real : CRule.HoldsFX rule24_corrected.heads rule24_corrected .real := by
  refine ⟨by simp [Supported, rule24_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule24_corrected, rule24] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := Laws.realWith E
  refine ⟨_, _, hasDerivAt_log_form (A := env "A") (B := env "B") (C := env "C") L.fn (LogOn.abs E) N0 e0 (by simpa using hF.self_of_nhds), ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (Interp.real.withExt E).cos (env "d" + env "e" * t) +
      env "c" * (Interp.real.withExt E).sin (env "d" + env "e" * t))⁻¹
  · simpa [N0, e0, absDefined_real, lnDefined_abs_real] using hv

theorem rule24_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule24_off_cut_nondegenerate.heads rule24_off_cut_nondegenerate .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule24_off_cut_nondegenerate.heads])
    (fun E _ => log_thin (by simp [rule24_off_cut_nondegenerate, rule24]) (by simp [rule24_off_cut_nondegenerate, rule24])) fun E _ env hc t hF => ?_
  simp only [rule24_off_cut_nondegenerate, rule24, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := Laws.offLog E
  refine ⟨_, _, hasDerivAt_log_form (A := env "A") (B := env "B") (C := env "C") L.fn (LogOn.offLog E) N0 e0 hF.self_of_nhds.2, ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (offLog E).cos (env "d" + env "e" * t) +
      env "c" * (offLog E).sin (env "d" + env "e" * t))⁻¹
  · exact ⟨N0, hv.2, mul_ne_zero e0 N0⟩

/-- `rule25` over ℝ with a change: `ln|a + b cos θ + c sin θ|` for `ln(a + b cos θ + c sin θ)`. Without it:
the integrand has a value where a + b cos θ + c sin θ < 0, but the logarithm has none there. -/
def rule25_corrected : CRule := {rule25 with
  id := rule25.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1)))))}

/-- The heads `rule25_corrected` uses. -/
def rule25_corrected.heads : List OSR.HeadSem := []

/-- `rule25` over ℂ with a change: the points where a + b cos θ + c sin θ is a real number ≤ 0 are left
out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rule25_off_cut_nondegenerate : CRule := {rule25 with
  id := rule25.id ++ "_off_cut_nondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rule25_off_cut_nondegenerate` uses. -/
def rule25_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule25_corrected_v2fractional_real : CRule.HoldsFX rule25_corrected.heads rule25_corrected .real := by
  refine ⟨by simp [Supported, rule25_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule25_corrected, rule25] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := Laws.realWith E
  refine ⟨_, _, hasDerivAt_log_form (A := env "A") (B := 0) (C := env "C") L.fn (LogOn.abs E) N0 e0 (by simpa using hF.self_of_nhds), ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (Interp.real.withExt E).cos (env "d" + env "e" * t) +
      env "c" * (Interp.real.withExt E).sin (env "d" + env "e" * t))⁻¹
  · simpa [N0, e0, absDefined_real, lnDefined_abs_real] using hv

theorem rule25_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule25_off_cut_nondegenerate.heads rule25_off_cut_nondegenerate .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule25_off_cut_nondegenerate.heads])
    (fun E _ => log_thin (by simp [rule25_off_cut_nondegenerate, rule25]) (by simp [rule25_off_cut_nondegenerate, rule25])) fun E _ env hc t hF => ?_
  simp only [rule25_off_cut_nondegenerate, rule25, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := Laws.offLog E
  refine ⟨_, _, hasDerivAt_log_form (A := env "A") (B := 0) (C := env "C") L.fn (LogOn.offLog E) N0 e0 hF.self_of_nhds.2, ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (offLog E).cos (env "d" + env "e" * t) +
      env "c" * (offLog E).sin (env "d" + env "e" * t))⁻¹
  · exact ⟨N0, hv.2, mul_ne_zero e0 N0⟩

/-- `rule26` over ℝ with a change: `ln|a + b cos θ + c sin θ|` for `ln(a + b cos θ + c sin θ)`. Without it:
the integrand has a value where a + b cos θ + c sin θ < 0, but the logarithm has none there. -/
def rule26_corrected : CRule := {rule26 with
  id := rule26.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "B")) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1)))))}

/-- The heads `rule26_corrected` uses. -/
def rule26_corrected.heads : List OSR.HeadSem := []

/-- `rule26` over ℂ with a change: the points where a + b cos θ + c sin θ is a real number ≤ 0 are left
out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rule26_off_cut_nondegenerate : CRule := {rule26 with
  id := rule26.id ++ "_off_cut_nondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rule26_off_cut_nondegenerate` uses. -/
def rule26_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule26_corrected_v2fractional_real : CRule.HoldsFX rule26_corrected.heads rule26_corrected .real := by
  refine ⟨by simp [Supported, rule26_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule26_corrected, rule26] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := Laws.realWith E
  refine ⟨_, _, hasDerivAt_log_form (A := env "A") (B := env "B") (C := 0) L.fn (LogOn.abs E) N0 e0 (by simpa using hF.self_of_nhds), ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (Interp.real.withExt E).cos (env "d" + env "e" * t) +
      env "c" * (Interp.real.withExt E).sin (env "d" + env "e" * t))⁻¹
  · simpa [N0, e0, absDefined_real, lnDefined_abs_real] using hv

theorem rule26_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule26_off_cut_nondegenerate.heads rule26_off_cut_nondegenerate .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule26_off_cut_nondegenerate.heads])
    (fun E _ => log_thin (by simp [rule26_off_cut_nondegenerate, rule26]) (by simp [rule26_off_cut_nondegenerate, rule26])) fun E _ env hc t hF => ?_
  simp only [rule26_off_cut_nondegenerate, rule26, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, hA, -, e0, -⟩ := hc
  have L := Laws.offLog E
  refine ⟨_, _, hasDerivAt_log_form (A := env "A") (B := env "B") (C := 0) L.fn (LogOn.offLog E) N0 e0 hF.self_of_nhds.2, ?_,
    hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · linear_combination hA * (env "b" ^ 2 + env "c" ^ 2)⁻¹ * (env "a" + env "b" * (offLog E).cos (env "d" + env "e" * t) +
      env "c" * (offLog E).sin (env "d" + env "e" * t))⁻¹
  · exact ⟨N0, hv.2, mul_ne_zero e0 N0⟩

/-- `rule27` over ℝ with a change: `ln|a + b cos θ + c sin θ|` for `ln(a + b cos θ + c sin θ)`. Without it:
the integrand has a value where a + b cos θ + c sin θ < 0, but the logarithm has none there. -/
def rule27_corrected : CRule := {rule27 with
  id := rule27.id ++ "_corrected"
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))))) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int (-1)))) (.var "I1")))}

/-- The heads `rule27_corrected` uses. -/
def rule27_corrected.heads : List OSR.HeadSem := []

/-- `rule27` over ℂ with a change: the points where a + b cos θ + c sin θ is a real number ≤ 0 are left
out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rule27_off_cut_nondegenerate : CRule := {rule27 with
  id := rule27.id ++ "_off_cut_nondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rule27_off_cut_nondegenerate` uses. -/
def rule27_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule27_corrected_v2fractional_real : CRule.HoldsFX rule27_corrected.heads rule27_corrected .real := by
  refine ⟨by simp [Supported, rule27_corrected.heads], fun E _ env hc t hF => ?_⟩
  have L := Laws.realWith E
  replace hc := L.conds hc
  refine L.rec_one_at (hF.eventually_nhds.mono fun s hs => ?_)
  replace hs := (L.read _ _).2.1 hs.self_of_nhds
  simp only [rule27_corrected, rule27] at hc hs ⊢
  read_rule at hc hs ⊢
  obtain ⟨N0, -, -, e0, -⟩ := hc
  refine ⟨_, fun _ => _, _, fun v z => rfl, hasDerivAt_log_form (A := env "A") L.fn (LogOn.abs E) N0 e0 (by simpa using hs),
    hasDerivAt_const _ _, by simpa using hs, by simpa [N0, e0, absDefined_real, lnDefined_abs_real] using hs, by ring⟩

theorem rule27_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule27_off_cut_nondegenerate.heads rule27_off_cut_nondegenerate .complex := by
  refine holdsFX_offCut_near_rec (by decide) rfl (by simp [Supported, rule27_off_cut_nondegenerate.heads])
    (fun E _ => log_thin (by simp [rule27_off_cut_nondegenerate, rule27]) (by simp [rule27_off_cut_nondegenerate, rule27])) fun E _ env hc t hF => ?_
  replace hF := hF.self_of_nhds
  simp only [rule27_off_cut_nondegenerate, rule27, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨N0, -, -, e0, -⟩ := hc
  have L := Laws.offLog E
  exact ⟨_, fun _ => _, _, fun v z => rfl, hasDerivAt_log_form (A := env "A") L.fn (LogOn.offLog E) N0 e0 hF.2,
    hasDerivAt_const _ _, hF.1, ⟨⟨N0, hF.2, mul_ne_zero e0 N0⟩, N0⟩, by ring⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule3` with a change: the zeros of c cos θ - b sin θ are left out (`excluded`). Without it: the
integrand has a value where a = b cos θ + c sin θ, but the result divides by 0 there. -/
def rule3_nondegenerate : CRule := {rule3 with
  id := rule3.id ++ "_nondegenerate"
  excluded := [(.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rule3_nondegenerate` uses. -/
def rule3_nondegenerate.heads : List OSR.HeadSem := []

/-- `rule1` with a change: the zeros of a + b cos θ + c sin θ are left out (`excluded`). Without it: over
ℝ the integrand is 0 there, but the result divides by it. -/
def rule1_nondegenerate : CRule := {rule1 with
  id := rule1.id ++ "_nondegenerate"
  excluded := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rule1_nondegenerate` uses. -/
def rule1_nondegenerate.heads : List OSR.HeadSem := []

theorem rule3_nondegenerate_isolated (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.excluded := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  replace hc := L.conds hc
  simp only [rule3_nondegenerate, rule3] at hc
  read_rule at hc
  obtain ⟨ha, a0, -, e0, -⟩ := hc
  refine (cosine_sub_sine_isolated (b := env "b") (c := env "c") (d := env "d") L.fn e0 (fun h => pow_ne_zero 2 a0 ?_)).mono fun v hv =>
    ⟨(L.read _ _).2.2 (by simp [Dom]), by rw [(L.read _ _).1]; simpa [val] using hv⟩
  linear_combination ha + h

theorem rule1_nondegenerate_isolated (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule1_nondegenerate.conditions rule1_nondegenerate.body rule1_nondegenerate.excluded := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  replace hc := L.conds hc
  simp only [rule1_nondegenerate, rule1] at hc
  read_rule at hc
  obtain ⟨ha, a0, -, e0, -⟩ := hc
  exact (cosine_add_sine_isolated (b := env "b") (c := env "c") (d := env "d") L.fn e0 (by linear_combination ha) a0).mono fun v hv =>
    ⟨(L.read _ _).2.2 (by simp [Dom]), by rw [(L.read _ _).1]; simpa [val] using hv⟩

theorem rule3_nondegenerate_away (L : Laws I P) : AntiderivHoldsUnderF I P "x" rule3_nondegenerate.conditions
    (away rule3_nondegenerate.body rule3_nondegenerate.excluded) rule3_nondegenerate.result := by
  refine antiderivHoldsUnderF_away.2 fun env hc t hF => ?_
  replace hc := L.conds hc
  have hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule3_nondegenerate.body ∧
      ∀ e ∈ rule3_nondegenerate.excluded, val I P (Function.update env "x" v) e ≠ 0 :=
    hF.mono fun v hv => ⟨(L.read _ _).2.1 hv.1, fun e he => (L.read _ _).1 ▸ (hv.2 e he).2⟩
  simp only [rule3_nondegenerate, rule3, List.mem_singleton, forall_eq] at hc hF
  read_rule at hc hF
  obtain ⟨ha, a0, b0, e0, c0⟩ := hc
  refine L.antideriv_at (hasDerivAt_quotient_form (a := env "a") L.fn e0 c0 (by linear_combination ha) (by simpa using hF.self_of_nhds.1)
    hF.self_of_nhds.2) ?_ (hF.mono fun v hv => ⟨?_, ?_⟩)
  · simp only [rule3_nondegenerate, rule3]; read_rule; simp
  · simp only [rule3_nondegenerate, rule3]; read_rule; exact mul_ne_zero (mul_ne_zero c0 e0) hv.2
  · simp only [rule3_nondegenerate, rule3]; read_rule

theorem rule1_nondegenerate_away (L : Laws I P) (ic : InvCalc I) : AntiderivHoldsUnderF I P "x" rule1_nondegenerate.conditions
    (away rule1_nondegenerate.body rule1_nondegenerate.excluded) rule1_nondegenerate.result := by
  refine antiderivHoldsUnderF_away.2 fun env hc t hF => ?_
  replace hc := L.conds hc
  have hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule1_nondegenerate.body ∧
      ∀ e ∈ rule1_nondegenerate.excluded, val I P (Function.update env "x" v) e ≠ 0 :=
    hF.mono fun v hv => ⟨(L.read _ _).2.1 hv.1, fun e he => (L.read _ _).1 ▸ (hv.2 e he).2⟩
  simp only [rule1_nondegenerate, rule1, List.mem_singleton, forall_eq] at hc hF
  read_rule at hc hF
  obtain ⟨ha, a0, b0, e0, c0⟩ := hc
  refine L.antideriv_at (hasDerivAt_root_form (a := env "a") (d := env "d") L ic e0 (by linear_combination ha) hF.self_of_nhds.1 hF.self_of_nhds.2)
    ?_ (hF.mono fun v hv => ⟨?_, ?_⟩)
  · simp only [rule1_nondegenerate, rule1]; read_rule
  · simp only [rule1_nondegenerate, rule1]; read_rule; exact ⟨hv.1, mul_ne_zero e0 (L.root_ne hv.1 hv.2)⟩
  · simp only [rule1_nondegenerate, rule1]; read_rule

theorem rule3_nondegenerate_v2fractional_real : CRule.HoldsFX rule3_nondegenerate.heads rule3_nondegenerate .real :=
  ⟨by simp [Supported, rule3_nondegenerate.heads], fun E _ =>
    ⟨rule3_nondegenerate_isolated (Laws.realWith E), rule3_nondegenerate_away (Laws.realWith E)⟩⟩

theorem rule3_nondegenerate_v2fractional_complex : CRule.HoldsFX rule3_nondegenerate.heads rule3_nondegenerate .complex :=
  ⟨by simp [Supported, rule3_nondegenerate.heads], fun E _ =>
    ⟨rule3_nondegenerate_isolated (Laws.complexWith E), rule3_nondegenerate_away (Laws.complexWith E)⟩⟩

theorem rule1_nondegenerate_v2fractional_real : CRule.HoldsFX rule1_nondegenerate.heads rule1_nondegenerate .real :=
  ⟨by simp [Supported, rule1_nondegenerate.heads], fun E _ =>
    ⟨rule1_nondegenerate_isolated (Laws.realWith E), rule1_nondegenerate_away (Laws.realWith E) (invCalc_realWith E)⟩⟩

theorem rule1_nondegenerate_v2fractional_complex : CRule.HoldsFX rule1_nondegenerate.heads rule1_nondegenerate .complex :=
  ⟨by simp [Supported, rule1_nondegenerate.heads], fun E _ =>
    ⟨rule1_nondegenerate_isolated (Laws.complexWith E), rule1_nondegenerate_away (Laws.complexWith E) (invCalc_complexWith E)⟩⟩

end

end OSR.Rubi.S4_1_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_6.rule20_complex : OSR.Rubi.S4_1_6.rule20.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_6.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule20, OSR.Rubi.S4_1_6.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_6.rule20_nondegenerate_complex

theorem OSR.Rubi.S4_1_6.rule20_fractional_complex : OSR.Rubi.S4_1_6.rule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_6.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule20, OSR.Rubi.S4_1_6.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_6.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_6.rule20_fractional_real : OSR.Rubi.S4_1_6.rule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_6.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule20, OSR.Rubi.S4_1_6.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_6.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_6.rule20_real : OSR.Rubi.S4_1_6.rule20.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_6.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule20, OSR.Rubi.S4_1_6.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_6.rule20_nondegenerate_real

theorem OSR.Rubi.S4_1_6.rule2_fractional_complex : OSR.Rubi.S4_1_6.rule2.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_6.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule2, OSR.Rubi.S4_1_6.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule2])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_6.rule2_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_6.rule2_fractional_real : OSR.Rubi.S4_1_6.rule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_6.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule2, OSR.Rubi.S4_1_6.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule2])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_6.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_6.rule2_real : OSR.Rubi.S4_1_6.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_6.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule2, OSR.Rubi.S4_1_6.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule2])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_6.rule2_nondegenerate_real

theorem OSR.Rubi.S4_1_6.rule5_complex : OSR.Rubi.S4_1_6.rule5.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_6.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule5, OSR.Rubi.S4_1_6.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_6.rule5_nondegenerate_complex

theorem OSR.Rubi.S4_1_6.rule5_fractional_complex : OSR.Rubi.S4_1_6.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_6.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule5, OSR.Rubi.S4_1_6.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_6.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_6.rule5_fractional_real : OSR.Rubi.S4_1_6.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_6.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule5, OSR.Rubi.S4_1_6.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_6.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_6.rule5_real : OSR.Rubi.S4_1_6.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_6.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule5, OSR.Rubi.S4_1_6.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_6.rule5_nondegenerate_real

theorem OSR.Rubi.S4_1_6.rule9_complex : OSR.Rubi.S4_1_6.rule9.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule9, OSR.Rubi.S4_1_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_1_6.rule9])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_6.rule9_nondegenerate_complex

theorem OSR.Rubi.S4_1_6.rule9_fractional_complex : OSR.Rubi.S4_1_6.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule9, OSR.Rubi.S4_1_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_1_6.rule9])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_6.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_6.rule9_fractional_real : OSR.Rubi.S4_1_6.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule9, OSR.Rubi.S4_1_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_1_6.rule9])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_6.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_6.rule9_real : OSR.Rubi.S4_1_6.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_6.rule9, OSR.Rubi.S4_1_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_1_6.rule9])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_6.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_6.rule9_nondegenerate_real
