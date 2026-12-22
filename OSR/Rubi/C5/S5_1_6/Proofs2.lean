module

public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_1_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseSine
public import OSR.Toolkit.InverseTrigonometric
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.RealTrigRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_6

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

def zeroA (key : String) : ℝ := if key="n" ∨ key="p" then 1 else 0

/-- `S5_1_6.rule29_nondegenerate`, stated through its shared definition. -/
def rule29_nondegenerate : CRule := Toolkit.rubi516r29Nondeg

/-- counterexample: The source admits a = 0 while the residual is undefined. Add a ≠ 0. -/
theorem rule29_nondegenerate_counterexample_real : ¬ rule29_nondegenerate.Holds .real := by
  show ¬ Toolkit.rubi516r29Nondeg.Holds .real
  show ¬ AntiderivSubstHolds Interp.real "x" Toolkit.rubi516r29Nondeg.conditions Toolkit.rubi516r29Nondeg.body Toolkit.rubi516r29Nondeg.result Toolkit.rubi516r29Nondeg.integrals Toolkit.rubi516r29Nondeg.substs
  apply not_antiderivSubstHolds_integrand zeroA (1:ℝ)
  · norm_num [Toolkit.rubi516r29Nondeg, zeroA, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1:ℝ)≠0)] with w hw
    norm_num [Toolkit.rubi516r29Nondeg, zeroA, Defined, eval, Interp.real, hw]
  · refine ⟨_,List.mem_cons_self,?_⟩
    norm_num [Toolkit.rubi516r29Nondeg, zeroA, substAt, Defined, eval, Interp.real, Real.cos_pi_div_two]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

/-- Preserve the original transform; exclude the constant argument that maps to a pole of tan. -/
def rule29_nondegenerate_proposal : CRule := { Toolkit.rubi516r29Nondeg with
  conditions := .ne (.var "a") (.int 0) :: Toolkit.rubi516r29Nondeg.conditions }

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

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule33_fractional_real : CRule.HoldsF rule33 .real :=
  antiderivSubstHoldsF_sign (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 0)
      rfl))
    refine ⟨√(-env "b") / env "b", fun v => √(1 + env "b" * v ^ 2), fun v hF => ?_⟩
    dsimp only [rule33] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨⟨-, h₁, h₂⟩, k⟩, h₃, h₄⟩ := hF₀
    have hU : 0 < 1 + env "b" * v ^ 2 := lt_of_le_of_ne h₃ fun h => h₄ (by rw [← h, Real.sqrt_zero])
    have hUv := Real.sq_sqrt hU.le
    have hy := Real.sqrt_pos.2 hU
    have hy₁ : √(1 + env "b" * v ^ 2) ≠ 1 := fun h => by
      rw [h, Real.arccos_one] at k
      simp at k
    have h₅ : 0 < 1 + -1 * √(1 + env "b" * v ^ 2) ^ 2 := by
      have := lt_of_le_of_ne h₂ hy₁
      nlinarith
    have hv : v ≠ 0 := by
      rintro rfl
      norm_num at hUv
      norm_num at h₅
    have hb' : 0 < -env "b" := by
      by_contra h
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (sq_nonneg v)]
    have e : √(-1 * env "b" * v ^ 2) = √(-env "b") * |v| := by
      rw [show -1 * env "b" * v ^ 2 = -env "b" * v ^ 2 by ring, Real.sqrt_mul hb'.le,
        Real.sqrt_sq_eq_abs]
    have p : 0 ≤ -1 * env "b" * v ^ 2 := by nlinarith
    have e₁ : √(1 + -1 * √(1 + env "b" * v ^ 2) ^ 2) = √(-env "b") * |v| := by
      rw [← e, hUv]
      ring_nf
    have s := Real.sqrt_pos.2 hb'
    have hv' := abs_ne_zero.2 hv
    have hd := (((hasStrictDerivAt_pow 2 v).const_mul (env "b")).const_add 1).sqrt hU.ne'
    rw [e₁]
    refine ⟨hv, hU.le, fun E hE hx => ?_, ⟨⟨⟨h₁, h₂⟩, k⟩, h₅.le, mul_ne_zero s.ne' hv'⟩, _, hd, ?_,
      ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), e]
      exact ⟨⟨p, mul_ne_zero hb hv⟩, by ring⟩
    · simp [hb, hv, hy.ne']
    · generalize Real.arccos √(1 + env "b" * v ^ 2) ^ env "n" = T
      generalize √(1 + env "b" * v ^ 2) = Y at *
      generalize √(-env "b") = S at *
      field_simp
      norm_num
      ring

end

/-! Substitutions with a factor that changes sign -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ => sign_away_withExt E (by decide) (by decide)
    fun env H₀ => by
    have hb₀ : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 0)
      rfl))
    refine ⟨√(-env "b") / env "b", fun v => √(1 + env "b" * v ^ 2), fun v hv hF => ?_⟩
    dsimp only [rule32, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    obtain ⟨⟨⟨-, h₁, h₂⟩, k⟩, h₃, h₄⟩ := hF
    have hb := hb₀
    have hU : 0 < 1 + env "b" * v ^ 2 := lt_of_le_of_ne h₃ fun h => h₄ (by rw [← h, Real.sqrt_zero])
    have hUv := Real.sq_sqrt hU.le
    have hy := Real.sqrt_pos.2 hU
    have hy₁ : √(1 + env "b" * v ^ 2) ≠ 1 := fun h => by
      rw [h] at hUv
      exact mul_ne_zero hb (pow_ne_zero 2 hv) (by linarith)
    have h₅ : 0 < 1 + -1 * √(1 + env "b" * v ^ 2) ^ 2 := by
      have := lt_of_le_of_ne h₂ hy₁
      nlinarith
    have hb' : 0 < -env "b" := by
      by_contra h
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (sq_nonneg v)]
    have e : √(-1 * env "b" * v ^ 2) = √(-env "b") * |v| := by
      rw [show -1 * env "b" * v ^ 2 = -env "b" * v ^ 2 by ring, Real.sqrt_mul hb'.le,
        Real.sqrt_sq_eq_abs]
    have p : 0 ≤ -1 * env "b" * v ^ 2 := by nlinarith
    have e₁ : √(1 + -1 * √(1 + env "b" * v ^ 2) ^ 2) = √(-env "b") * |v| := by
      rw [← e, hUv]
      ring_nf
    have s := Real.sqrt_pos.2 hb'
    have hv' := abs_ne_zero.2 hv
    have hd := (((hasStrictDerivAt_pow 2 v).const_mul (env "b")).const_add 1).sqrt hU.ne'
    rw [e₁]
    refine ⟨hU.le, fun E hE hx => ?_, ⟨⟨⟨h₁, h₂⟩, k⟩, h₅.le, mul_ne_zero s.ne' hv'⟩, _, hd, ?_, ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), e]
      exact ⟨⟨p, mul_ne_zero hb hv⟩, by ring⟩
    · simp [hb, hv, hy.ne']
    · generalize Real.arcsin √(1 + env "b" * v ^ 2) ^ env "n" = T
      generalize √(1 + env "b" * v ^ 2) = Y at *
      generalize √(-env "b") = S at *
      field_simp
      norm_num
      ring⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions (away rule26.body rule26.excluded) rule26.result
        rule26.integrals := by
  refine L.reduction_near (derivative% rule26) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule26, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + 2) (r := P.pow (a + b
      * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d * x ^ 2)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + 2 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b
      * I.fn .arcsin (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + 1 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 4 * b ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show 4 * b ^ 2 * (n + 1) * (n + 2) = 4 * (n + 1) * (n + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : 2 * b * d * (n + 1) * x ≠ 0 := by
    rw [show 2 * b * d * (n + 1) * x = 2 * b * d * x * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)) (hn1)
  have hn5 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := arcsin_sq ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.1) H4 H5 (by ring)
  have hn6 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn5 (by linear_combination h + (-1) * hq1)
  have hn7 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination -(d * x ^ 2) * h)
  have hn8 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H5)) (hn7)
  refine ⟨⟨H6, hp1.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ H6)), H6, hp2.1⟩, hn4⟩, hn3⟩,
      fun _ => FnDeriv.arcsin ic H6 hn5 rfl, fun _ => hn8, fun _ => FnDeriv.arcsin ic H6 hn5 rfl⟩,
      ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + I.fn .arcsin (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n + 4 * b * c + 2 * b * d * n
      * x ^ 2 + 2 * b * d * x ^ 2)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (n + 1) * (2
      * c + d * x ^ 2))) (show I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2
      * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H6)))
  refine eq_of_relation ((P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n
      * (a + I.fn .arcsin (c + d * x ^ 2) * b)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hs1 ?_
  refine eq_of_relation ((-(P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n
      * (a + I.fn .arcsin (c + d * x ^ 2) * b))) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hq1 ?_
  have hn9 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn10 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn11 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn9)) (hn10)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H6)) hn11)
  have hn12 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn13 : n + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn14 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.fn .arcsin (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  generalize eD3 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D3 at *
  generalize eD4 : 2 * c + d * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule26_v2fractional_real :
    CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    ⟨excludedIsolated_x _ _,
        rule26_reduction (Laws.realWith E) (OrderLaws.realWith E) (InvCalc.realWith E)⟩⟩

theorem rule26_v2fractional_complex :
    CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    ⟨excludedIsolated_x _ _,
        rule26_reduction (Laws.complexWith E) (OrderLaws.complexWith E) (InvCalc.complexWith E)⟩⟩

theorem rule27_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule27.conditions (away rule27.body rule27.excluded) rule27.result
        rule27.integrals := by
  refine L.reduction_near (derivative% rule27) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule27, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + 2) (r := P.pow (a + b
      * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d * x ^ 2)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + 2 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b
      * I.fn .arccos (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + 1 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 4 * b ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show 4 * b ^ 2 * (n + 1) * (n + 2) = 4 * (n + 1) * (n + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : 2 * b * d * (n + 1) * x ≠ 0 := by
    rw [show 2 * b * d * (n + 1) * x = 2 * b * d * x * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)) (hn1)
  have hn5 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := arccos_sq ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.1) H4 H5 (by ring)
  have hn6 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn5 (by linear_combination h + (-1) * hq1)
  have hn7 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination -(d * x ^ 2) * h)
  have hn8 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H5)) (hn7)
  refine ⟨⟨H6, hp1.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))), H6, hp2.1⟩,
      hn4⟩, hn3⟩, fun _ => FnDeriv.arccos ic H6 hn5 rfl, fun _ => hn8,
      fun _ => FnDeriv.arccos ic H6 hn5 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (-(a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2) - I.fn .arccos (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n + 4 * b * c + 2 * b * d * n
      * x ^ 2 + 2 * b * d * x ^ 2)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (n + 1) * (2
      * c + d * x ^ 2))) (show I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2
      * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H6))))
  refine eq_of_relation ((-(P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n
      * (a + I.fn .arccos (c + d * x ^ 2) * b))) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hs1 ?_
  refine eq_of_relation ((P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n
      * (a + I.fn .arccos (c + d * x ^ 2) * b)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hq1 ?_
  have hn9 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn10 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn11 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn9)) (hn10)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))) hn11)
  have hn12 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn13 : n + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn14 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.fn .arccos (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  generalize eD3 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D3 at *
  generalize eD4 : 2 * c + d * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule27_v2fractional_real :
    CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    ⟨excludedIsolated_x _ _,
        rule27_reduction (Laws.realWith E) (OrderLaws.realWith E) (InvCalc.realWith E)⟩⟩

theorem rule27_v2fractional_complex :
    CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    ⟨excludedIsolated_x _ _,
        rule27_reduction (Laws.complexWith E) (OrderLaws.complexWith E) (InvCalc.complexWith E)⟩⟩

end

end OSR.Rubi.S5_1_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S5_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule30_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * c⁻¹ + b * P.pow x n * c⁻¹)⁻¹ = c * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * c⁻¹ + b * P.pow x n * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * P.pow x n * c⁻¹ = ((P.pow x n
        * b + a)) / (c) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rule30_fractional_real : rule30.HoldsF .real := rule30_linear Laws.real

theorem rule30_fractional_complex : rule30.HoldsF .complex := rule30_linear Laws.complex

theorem rule31_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * c⁻¹ + b * P.pow x n * c⁻¹)⁻¹ = c * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * c⁻¹ + b * P.pow x n * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * P.pow x n * c⁻¹ = ((P.pow x n
        * b + a)) / (c) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_linear Laws.real

theorem rule31_fractional_complex : rule31.HoldsF .complex := rule31_linear Laws.complex

end

end OSR.Rubi.S5_1_6
