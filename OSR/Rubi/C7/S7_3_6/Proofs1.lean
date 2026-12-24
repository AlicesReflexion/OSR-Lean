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
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_6.Lemmas
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_6

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem recursive {F H:Expr} {cs:List Cond}
    (point: ∀ (env:String→ℝ), (∀ g ∈ cs, g.Holds Interp.real env) → ∀ w,
      let E := Function.update env "x" w
      Defined Interp.real E F → Defined Interp.real E H ∧ eval Interp.real E F = eval Interp.real E H) :
    AntiderivRecHolds Interp.real "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  constructor
  · intro j hj; simp only [List.mem_singleton] at hj; subst j
    filter_upwards [source] with w hw using (point env guards w hw).1
  · intro Φ slopes
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [(point env guards t source.self_of_nhds).2]
    simpa [eval,recEnv] using slopes ("I1",H) (by simp)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem splitEvenNecessary {r n : ℝ} {p j : ℤ} (h : intValue? r=some p)
    (h' : intValue? (r+n*2⁻¹)=some j) : intValue? (n*2⁻¹)=some (j-p) := by
  apply (intValue?_eq _ _).2
  push_cast
  linarith [(intValue?_eq _ _).1 h,(intValue?_eq _ _).1 h']

end

section
open OSR OSR.Calculus

def rule18_nondegenerate : CRule := {rule18 with id := rule18.id ++ "_nondegenerate", conditions := [.eq (Toolkit.Statements.lp50HyperRules_add (Toolkit.Statements.lp50HyperRules_mul (Toolkit.Statements.lp50HyperRules_pow (.var "a") (.int (2))) (.var "c")) (.var "d")) (.int (0)), .or (.int (.var "p")) (.gt (.var "c") (.int (0)))] ++ [.int (Toolkit.Statements.lp50HyperRules_mul (.var "n") (Toolkit.Statements.lp50HyperRules_pow (.int 2) (.int (-1))))]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.notNegHalf _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.notHalf _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus

def rule9_nondegenerate : CRule := {rule9 with
  id := rule9.id ++ "_nondegenerate"
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "p")] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem atanhLinFixed_step (I : Interp K) : WeightedStep I rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rule9_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have hd := gs rule9_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule9_nondegenerate,rule9,Cond.Holds,Defined,eval] at hd
  project [rule9_nondegenerate,rule9,_root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff,weightedEnv,Defined,eval,two,neg,hj,hd] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*x⁻¹ = env "d"*(1 + env "c"*x*(env "d")⁻¹)/x := by
    field_simp [hx,hd]
    ring
  have law := Toolkit.lp55AngleProofs_factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  constructor
  · exact by grind
  · rw [law.2]
    ring

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := scaled (by decide) (atanhLinFixed_step .real)

theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex := scaled (by decide) (atanhLinFixed_step .complex)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rule11_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨⟨hx, hC⟩, hA⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := L.exp_arctanh_half n hA
  have e : 1 + -1 * a * x = 1 + -(a * x) := by ring
  rw [e]
  exact ⟨⟨⟨⟨hx, hC⟩, h1⟩, h2, h3⟩, by rw [h4]; ring⟩

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_linear FunLaws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_linear FunLaws.complex

end

end OSR.Rubi.S7_3_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_6.rule9_complex : OSR.Rubi.S7_3_6.rule9.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S7_3_6.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_6.rule9, OSR.Rubi.S7_3_6.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_6.rule9_nondegenerate_complex

theorem OSR.Rubi.S7_3_6.rule9_real : OSR.Rubi.S7_3_6.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_6.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_6.rule9, OSR.Rubi.S7_3_6.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_6.rule9_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_exponential_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule6_exponential.conditions rule6_exponential.body rule6_exponential.result rule6_exponential.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6_exponential, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a at *
  obtain ⟨hq, ⟨k, hk⟩, -, -, -, -, hc0, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain rfl : n = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hv := L.pow.ne_zero _ _ h2
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_arctanh_half ((2 * k + 1 : ℤ) : 𝕜) h3
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + a * x) (1 + -(a * x)) 1 1 (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h14 : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  have h15 : 1 + -(a * x) ≠ 0 := fun h => hv (by rw [h14, h, mul_zero])
  have p1 := L.shift (e := p + -1 * ((2 * k + 1 : ℤ) : 𝕜)) 1 (-(2 * k + 1)) h2 rfl
    (by push_cast; ring) rfl
  have p2 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) hc0 rfl rfl
  have p3 := L.shift (e := ((2 * k + 1 : ℤ) : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = (1 + a * x) * (1 + -(a * x)) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨⟨⟨h1, p1.1⟩, h13⟩, p2.1, ?_⟩
  have h17 : (c + d * x) ^ (-(2 * k + 1)) =
      (c ^ (2 * k + 1))⁻¹ * (P.pow (1 + -(a * x)) (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [h14, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ (2 * k + 1) ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

theorem rule6_exponential_fractional_real : rule6_exponential.HoldsF .real := rule6_exponential_linear FunLaws.real

theorem rule6_exponential_fractional_complex : rule6_exponential.HoldsF .complex := rule6_exponential_linear FunLaws.complex

theorem rule6_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a at *
  obtain ⟨hq, ⟨k, hk⟩, -, -, -, -, hc0, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain rfl : n = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hv := L.pow.ne_zero _ _ h2
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_arctanh_half ((2 * k + 1 : ℤ) : 𝕜) h3
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + a * x) (1 + -(a * x)) 1 1 (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h14 : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  have h15 : 1 + -(a * x) ≠ 0 := fun h => hv (by rw [h14, h, mul_zero])
  have p1 := L.shift (e := p + -1 * ((2 * k + 1 : ℤ) : 𝕜)) 1 (-(2 * k + 1)) h2 rfl
    (by push_cast; ring) rfl
  have p2 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) hc0 rfl rfl
  have p3 := L.shift (e := ((2 * k + 1 : ℤ) : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = (1 + a * x) * (1 + -(a * x)) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨⟨⟨h1, p1.1⟩, h13⟩, p2.1, ?_⟩
  have h17 : (c + d * x) ^ (-(2 * k + 1)) =
      (c ^ (2 * k + 1))⁻¹ * (P.pow (1 + -(a * x)) (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [h14, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ (2 * k + 1) ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_linear FunLaws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_linear FunLaws.complex

theorem rule7_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨-, hc0, H1, H2, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_arctanh_half n h2
  rw [show c + d * x = c * (1 + d * x * c⁻¹) by field_simp] at h1 ⊢
  obtain ⟨e1, e2, e3⟩ := L.scale c _ p hc0 h1
  rw [show -1 * a * x = -(a * x) by ring, h3, e3]
  exact ⟨⟨⟨⟨H2, e2⟩, d1⟩, d2, d3⟩, e1, by ring⟩

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_linear FunLaws.real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_linear FunLaws.complex

theorem rule8_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_arctanh_half n h2
  rw [show -1 * a * x = -(a * x) by ring, h3]
  exact ⟨⟨⟨h1, d1⟩, d2, d3⟩, by ring⟩

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_linear FunLaws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_linear FunLaws.complex

theorem rule19_exponent_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule19_exponent.conditions rule19_exponent.body rule19_exponent.result rule19_exponent.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19_exponent, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + -1 * (2 * (k : 𝕜)) * 2⁻¹) 1 (-k) h1 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.int_pow (e := 2 * (k : 𝕜)) (k + k) h3 (by push_cast; ring) rfl
  rw [h5, p1.2, p2.2, p3.2]
  refine ⟨⟨p1.1, p3.1⟩, p2.1, ?_⟩
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [zpow_neg, h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h3, zpow_one]
  field_simp

theorem rule19_exponent_fractional_real : rule19_exponent.HoldsF .real := rule19_exponent_linear FunLaws.real

theorem rule19_exponent_fractional_complex : rule19_exponent.HoldsF .complex := rule19_exponent_linear FunLaws.complex

theorem rule20_exponent_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule20_exponent.conditions rule20_exponent.body rule20_exponent.result rule20_exponent.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20_exponent, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h1 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.int_pow (e := 2 * (k : 𝕜)) (k + k) h4 (by push_cast; ring) rfl
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [show 1 + -1 * a * x = 1 + -(a * x) by ring, h5, p1.2, p2.2, p3.2]
  refine ⟨⟨p1.1, p3.1, zpow_ne_zero _ h4⟩, ⟨p2.1, h7⟩, ?_⟩
  rw [h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h4, zpow_one]
  field_simp

theorem rule20_exponent_fractional_real : rule20_exponent.HoldsF .real := rule20_exponent_linear FunLaws.real

theorem rule20_exponent_fractional_complex : rule20_exponent.HoldsF .complex := rule20_exponent_linear FunLaws.complex

theorem rule5_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, ⟨k, hk⟩, -, hc0, -⟩ := hc
  obtain ⟨h2, h3⟩ := hF
  obtain rfl : n = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hv := L.pow.ne_zero _ _ h2
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_arctanh_half ((2 * k + 1 : ℤ) : 𝕜) h3
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + a * x) (1 + -(a * x)) 1 1 (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h14 : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  have h15 : 1 + -(a * x) ≠ 0 := fun h => hv (by rw [h14, h, mul_zero])
  have p1 := L.shift (e := p + -1 * ((2 * k + 1 : ℤ) : 𝕜)) 1 (-(2 * k + 1)) h2 rfl
    (by push_cast; ring) rfl
  have p2 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) hc0 rfl rfl
  have p3 := L.shift (e := ((2 * k + 1 : ℤ) : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = (1 + a * x) * (1 + -(a * x)) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨⟨p1.1, h13⟩, p2.1, ?_⟩
  have h17 : (c + d * x) ^ (-(2 * k + 1)) =
      (c ^ (2 * k + 1))⁻¹ * (P.pow (1 + -(a * x)) (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [h14, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ (2 * k + 1) ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_linear FunLaws.real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_linear FunLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_exponent_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14_exponent.conditions rule14_exponent.body
        rule14_exponent.result rule14_exponent.integrals := by
  refine L.reduction (derivative% rule14_exponent) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14_exponent, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq1, Ho1, Ho2, H1, ⟨k1, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2)
      * (c + (-(a ^ 2 * c)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + (-(a ^ 2 * c))
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (mul_ne_zero (H4) (H2)) (H1)⟩,
      mul_ne_zero (H2) (H1)⟩, fun _ => FnDeriv.arctanh ic H6 rfl⟩, ?_⟩
  have hn1 : a * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) - 1) * h)
  have hn2 : a * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) + 1) * h)
  have hn3 : 1 + -(a * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(a * x) ^ 2 = (-1) * (a * x - 1) * (a * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : n ^ 2 + -1 * 4 * ((k1 : 𝕜) / 2 + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule14_exponent_fractional_real : rule14_exponent.HoldsF .real :=
    rule14_exponent_reduction Laws.real .real

theorem rule14_exponent_fractional_complex : rule14_exponent.HoldsF .complex :=
    rule14_exponent_reduction Laws.complex .complex

theorem rule23_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.reduction (derivative% rule23) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq1, Ho1, Ho2, ⟨k1, hi1⟩, H1, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq1
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2)
      * (c + (-(a ^ 2 * c)) * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + (-(a ^ 2 * c))
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * (-(a ^ 2 * c)) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * (-(a ^ 2 * c)) * ((k1 : 𝕜) / 2 + 1) = (-1) * c * ((k1 : 𝕜) + 2)
        * a ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H3)
  refine ⟨⟨H4, H5⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, fun _ => FnDeriv.arctanh ic H5 rfl⟩, ?_⟩
  have hn3 : a * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(a * x) - 1) * h)
  have hn4 : a * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(a * x) + 1) * h)
  have hn5 : 1 + -(a * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(a * x) ^ 2 = (-1) * (a * x - 1) * (a * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hn6 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule23_fractional_real : rule23.HoldsF .real := rule23_reduction Laws.real .real .real

theorem rule23_fractional_complex : rule23.HoldsF .complex :=
    rule23_reduction Laws.complex .complex .complex

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction (derivative% rule26) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq1, Ho1, Ho2, H1, ⟨k1, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2)
      * (c + (-(a ^ 2 * c)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + (-(a ^ 2 * c))
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (mul_ne_zero (H4) (H3)) (H1)⟩,
      mul_ne_zero (H3) (H1)⟩, fun _ => FnDeriv.arctanh ic H6 rfl⟩, ?_⟩
  have hn1 : a * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) - 1) * h)
  have hn2 : a * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) + 1) * h)
  have hn3 : 1 + -(a * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(a * x) ^ 2 = (-1) * (a * x - 1) * (a * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : n ^ 2 + -1 * 4 * ((k1 : 𝕜) / 2 + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_reduction Laws.real .real

theorem rule26_fractional_complex : rule26.HoldsF .complex := rule26_reduction Laws.complex .complex

end

end OSR.Rubi.S7_3_6
