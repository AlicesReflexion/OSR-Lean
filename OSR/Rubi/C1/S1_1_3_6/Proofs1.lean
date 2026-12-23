module

public import OSR.Toolkit.PowerSplit
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_3_6.Lemmas
public import OSR.Rubi.C1.S1_1_3_6.Proofs2
public import OSR.Rubi.C1.S1_1_3_6.Stated
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_6

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.intSum _root_.OSR.Rubi.S1_1_3_6.intDiff _root_.OSR.Rubi.S1_1_3_6.intDiffSucc

theorem factorPredecessor {x : ℝ} {n : ℤ} (hn : 0 < n ∨ x ≠ 0) :
    x^(n + -1) * x = x^n := by
  have h : n + -1 < 0 → x ≠ 0 := by rcases hn with h | h <;> grind
  simpa using (Toolkit.real_zpow_add_one_of (m := n + -1) h).symm

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_6_r10 with non-degeneracy conditions (numerically checked) -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_6_r10_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "g") (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "q"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "q", "m", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12182
  description := "RUBI 1.1.3.6 #10"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#10"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.intSum _root_.OSR.Rubi.S1_1_3_6.intDiff _root_.OSR.Rubi.S1_1_3_6.intDiffSucc
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))
local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

set_option maxHeartbeats 1500000 in
theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule12_nondegenerate.conditions rule12_nondegenerate.body rule12_nondegenerate.result rule12_nondegenerate.integrals
  refine BinomialProducts.openDerivative _ (BinomialProducts.explicitPart rule12_nondegenerate.result) (rule12_nondegenerate.integrals.head!.2)
    (BinomialProducts.coefficient rule12_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    integerParameters env t hF.self_of_nhds
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  simp [Cond.Holds, Defined, eval, Interp.real, hpcast] at hc2
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast, hmcast] at hc3
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  simp [Cond.Holds, Defined, eval, hncast, hpcast] at hc4
  have ht := hF.self_of_nhds
  simp [rule12_nondegenerate, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hnpos : 0 < kn := by exact_mod_cast hc1
  have hmn : 0 ≤ km-kn := by
    have h : (0:ℝ) < ((km-kn+1:ℤ):ℝ) := by push_cast; linarith
    have hi : (0:ℤ) < km-kn+1 := by exact_mod_cast h
    omega
  clear hcs
  have hS : km-kn < 0 → env "g" * t ≠ 0 := by
    intro h
    omega
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := BinomialProducts.primitiveDerivative (r := km-kn) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rule12_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rule12_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (env "g")^(kn + -1) * ((env "b")*(env "e") + -((env "a")*(env "f"))) * ((env "b")*(kn:ℝ)*((env "b")*(env "c") + -((env "a")*(env "d")))*((kp:ℝ)+1))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (BinomialProducts.explicitPart rule12_nondegenerate.result)) =
        fun z => C * ((env "g" * z)^((km-kn)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rule12_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rule12_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
    rw [Toolkit.real_zpow_add_one_of (x := (env "a" + env "b" * t ^ kn)) hU]
    have splitM : (env "g" * t) ^ km = (env "g" * t) ^ (km-kn) * ((env "g")^kn * t^kn) := by
      conv_lhs => rw [show km = (km-kn)+kn by omega]
      rw [zpow_add' (Or.inr (Or.inl (by omega))), mul_zpow (env "g") t kn]
    rw [splitM, ← factorPredecessor (x := env "g") (n := kn) (Or.inl hnpos)]
    generalize (env "g"*t)^(km-kn) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    generalize (env "g")^(kn + -1) = G
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_6_r14 with non-degeneracy conditions (numerically checked) -/
def rule16_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_6_r14_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "g") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "g") (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "q"))) (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1)))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "p", "q", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1))) (.int 0)]
  priority := 12106
  description := "RUBI 1.1.3.6 #14"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#14"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.intSum _root_.OSR.Rubi.S1_1_3_6.intDiff _root_.OSR.Rubi.S1_1_3_6.intDiffSucc
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))
local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

set_option maxHeartbeats 1500000 in
theorem rule16_nondegenerate_real : rule16_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule16_nondegenerate.conditions rule16_nondegenerate.body rule16_nondegenerate.result rule16_nondegenerate.integrals
  refine BinomialProducts.openDerivative _ (BinomialProducts.explicitPart rule16_nondegenerate.result) (rule16_nondegenerate.integrals.head!.2)
    (BinomialProducts.coefficient rule16_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    integerParameters env t hF.self_of_nhds
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast, hmcast] at hc2
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  simp [Cond.Holds, Defined, eval, hncast, hmcast, hpcast, hqcast] at hc3
  have ht := hF.self_of_nhds
  simp [rule16_nondegenerate, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hnpos : 0 < kn := by exact_mod_cast hc1
  have hmn : 0 ≤ km-kn := by
    have h : (0:ℝ) < ((km-kn+1:ℤ):ℝ) := by push_cast; linarith
    have hi : (0:ℤ) < km-kn+1 := by exact_mod_cast h
    omega
  clear hcs
  have hS : km-kn < 0 → env "g" * t ≠ 0 := by
    intro h
    omega
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := BinomialProducts.primitiveDerivative (r := km-kn) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rule16_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rule16_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (env "f")*(env "g")^(kn + -1) * ((env "b")*(env "d")*((km:ℝ)+(kn:ℝ)*((kp:ℝ)+(kq:ℝ)+1)+1))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (BinomialProducts.explicitPart rule16_nondegenerate.result)) =
        fun z => C * ((env "g" * z)^((km-kn)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rule16_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rule16_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
    have splitM : (env "g" * t) ^ km = (env "g" * t) ^ (km-kn) * ((env "g")^kn * t^kn) := by
      conv_lhs => rw [show km = (km-kn)+kn by omega]
      rw [zpow_add' (Or.inr (Or.inl (by omega))), mul_zpow (env "g") t kn]
    rw [splitM, ← factorPredecessor (x := env "g") (n := kn) (Or.inl hnpos)]
    generalize (env "g"*t)^(km-kn) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    generalize (env "g")^(kn + -1) = G
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_6_r15 with non-degeneracy conditions (numerically checked) -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_6_r15_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "g") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "n")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "q"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "p", "q", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12125
  description := "RUBI 1.1.3.6 #15"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#15"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.intSum _root_.OSR.Rubi.S1_1_3_6.intDiff _root_.OSR.Rubi.S1_1_3_6.intDiffSucc
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))
local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

set_option maxHeartbeats 1500000 in
theorem rule17_nondegenerate_real : rule17_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule17_nondegenerate.conditions rule17_nondegenerate.body rule17_nondegenerate.result rule17_nondegenerate.integrals
  refine BinomialProducts.openDerivative _ (BinomialProducts.explicitPart rule17_nondegenerate.result) (rule17_nondegenerate.integrals.head!.2)
    (BinomialProducts.coefficient rule17_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    integerParameters env t hF.self_of_nhds
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, Interp.real, hncast] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc2
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  simp [Cond.Holds, Defined, eval, hmcast] at hc3
  have ht := hF.self_of_nhds
  simp [rule17_nondegenerate, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hnpos : 0 < kn := by exact_mod_cast hc1
  have hmneg : km < -1 := by exact_mod_cast hc2
  have hgn : env "g" ≠ 0 := by assumption
  have htn : t ≠ 0 := by grind
  have hgpow := zpow_ne_zero kn hgn
  clear hcs
  have hS : km < 0 → env "g" * t ≠ 0 := by
    intro h
    apply mul_ne_zero <;> tauto
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := BinomialProducts.primitiveDerivative (r := km) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rule17_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rule17_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (env "e") * ((env "a")*(env "c")*(env "g")*((km:ℝ)+1))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (BinomialProducts.explicitPart rule17_nondegenerate.result)) =
        fun z => C * ((env "g" * z)^((km)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rule17_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rule17_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
    rw [zpow_add₀ (mul_ne_zero hgn htn) km kn, mul_zpow (env "g") t kn]
    generalize (env "g"*t)^(km) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    generalize (env "g")^kn = G at hgpow ⊢
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_6_r11 with non-degeneracy conditions (numerically checked) -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_6_r11_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "q", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12161
  description := "RUBI 1.1.3.6 #11"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:11" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#11"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.intSum _root_.OSR.Rubi.S1_1_3_6.intDiff _root_.OSR.Rubi.S1_1_3_6.intDiffSucc
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))
local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real := by
  intro env hc t hF
  apply rule29_nondegenerate_real env _ t hF
  intro c h
  simp only [rule29_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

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

/-- integration.rubi_1_1_3_6_r5 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_6_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "r"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19076
  description := "RUBI 1.1.3.6 #5"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:5" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#5"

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

set_option maxHeartbeats 1000000 in
/-- RUBI rule5_nondegenerate: `u = g(x)`. -/
theorem rubi1136r5Nondeg_holds (I : Interp 𝕜) (C : Calc I) :
    AntiderivSubstHolds I "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result rule5_nondegenerate.integrals
      rule5_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using Interp.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using Interp.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine antiderivSubst_chain_open C _ (rule5_nondegenerate.integrals.head!.2) (rule5_nondegenerate.substs.head!.2) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rule5_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.var "n") (.int 0)) (by simp [rule5_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc1
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hom1 : I.toInt? ((-1 : 𝕜) + (km : 𝕜)) = some (-1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : I.toInt? ((km : 𝕜) + (-1 : 𝕜)) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : I.toInt? ((1 : 𝕜) + (km : 𝕜)) = some (1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : I.toInt? ((km : 𝕜) + (1 : 𝕜)) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : I.toInt? ((-2 : 𝕜) + (km : 𝕜)) = some (-2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : I.toInt? ((km : 𝕜) + (-2 : 𝕜)) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : I.toInt? ((2 : 𝕜) + (km : 𝕜)) = some (2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : I.toInt? ((km : 𝕜) + (2 : 𝕜)) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : I.toInt? ((km : 𝕜) - 1) = some (km - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : I.toInt? ((km : 𝕜) - 2) = some (km - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : I.toInt? (env "m" + 1) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : I.toInt? (env "m" + 2) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : I.toInt? (env "m" + -1) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : I.toInt? (env "m" + -2) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hon1 : I.toInt? ((-1 : 𝕜) + (kn : 𝕜)) = some (-1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : I.toInt? ((kn : 𝕜) + (-1 : 𝕜)) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : I.toInt? ((1 : 𝕜) + (kn : 𝕜)) = some (1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : I.toInt? ((kn : 𝕜) + (1 : 𝕜)) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : I.toInt? ((-2 : 𝕜) + (kn : 𝕜)) = some (-2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : I.toInt? ((kn : 𝕜) + (-2 : 𝕜)) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : I.toInt? ((2 : 𝕜) + (kn : 𝕜)) = some (2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : I.toInt? ((kn : 𝕜) + (2 : 𝕜)) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : I.toInt? ((kn : 𝕜) - 1) = some (kn - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : I.toInt? ((kn : 𝕜) - 2) = some (kn - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hop1 : I.toInt? ((-1 : 𝕜) + (kp : 𝕜)) = some (-1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : I.toInt? ((kp : 𝕜) + (-1 : 𝕜)) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : I.toInt? ((1 : 𝕜) + (kp : 𝕜)) = some (1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : I.toInt? ((kp : 𝕜) + (1 : 𝕜)) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : I.toInt? ((-2 : 𝕜) + (kp : 𝕜)) = some (-2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : I.toInt? ((kp : 𝕜) + (-2 : 𝕜)) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : I.toInt? ((2 : 𝕜) + (kp : 𝕜)) = some (2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : I.toInt? ((kp : 𝕜) + (2 : 𝕜)) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : I.toInt? ((kp : 𝕜) - 1) = some (kp - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : I.toInt? ((kp : 𝕜) - 2) = some (kp - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : I.toInt? (env "p" + 1) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : I.toInt? (env "p" + 2) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : I.toInt? (env "p" + -1) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : I.toInt? (env "p" + -2) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hkq] at h0
  have heq : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hoq1 : I.toInt? ((-1 : 𝕜) + (kq : 𝕜)) = some (-1 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq1 : I.toInt? ((kq : 𝕜) + (-1 : 𝕜)) = some (kq + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq2 : I.toInt? ((1 : 𝕜) + (kq : 𝕜)) = some (1 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq2 : I.toInt? ((kq : 𝕜) + (1 : 𝕜)) = some (kq + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq3 : I.toInt? ((-2 : 𝕜) + (kq : 𝕜)) = some (-2 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq3 : I.toInt? ((kq : 𝕜) + (-2 : 𝕜)) = some (kq + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq4 : I.toInt? ((2 : 𝕜) + (kq : 𝕜)) = some (2 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq4 : I.toInt? ((kq : 𝕜) + (2 : 𝕜)) = some (kq + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsq1 : I.toInt? ((kq : 𝕜) - 1) = some (kq - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsq2 : I.toInt? ((kq : 𝕜) - 2) = some (kq - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkqp1 : I.toInt? (env "q" + 1) = some (kq + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqp2 : I.toInt? (env "q" + 2) = some (kq + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqm1 : I.toInt? (env "q" + -1) = some (kq + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqm2 : I.toInt? (env "q" + -2) = some (kq + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  rcases hkr : I.toInt? (env "r") with _ | kr
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hkr] at h0
  have her : env "r" = (kr : 𝕜) := (I.toInt?_eq _ _).1 hkr
  have hor1 : I.toInt? ((-1 : 𝕜) + (kr : 𝕜)) = some (-1 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr1 : I.toInt? ((kr : 𝕜) + (-1 : 𝕜)) = some (kr + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hor2 : I.toInt? ((1 : 𝕜) + (kr : 𝕜)) = some (1 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr2 : I.toInt? ((kr : 𝕜) + (1 : 𝕜)) = some (kr + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hor3 : I.toInt? ((-2 : 𝕜) + (kr : 𝕜)) = some (-2 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr3 : I.toInt? ((kr : 𝕜) + (-2 : 𝕜)) = some (kr + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hor4 : I.toInt? ((2 : 𝕜) + (kr : 𝕜)) = some (2 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr4 : I.toInt? ((kr : 𝕜) + (2 : 𝕜)) = some (kr + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsr1 : I.toInt? ((kr : 𝕜) - 1) = some (kr - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsr2 : I.toInt? ((kr : 𝕜) - 2) = some (kr - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkrp1 : I.toInt? (env "r" + 1) = some (kr + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hkrp2 : I.toInt? (env "r" + 2) = some (kr + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hkrm1 : I.toInt? (env "r" + -1) = some (kr + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hkrm2 : I.toInt? (env "r" + -2) = some (kr + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hzm : (km : 𝕜) = (kn : 𝕜) - 1 := by
    have h := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, (I.toInt?_eq _ _).1 hkm, (I.toInt?_eq _ _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1
  have h0 := hF.self_of_nhds
  simp [rule5_nondegenerate, Defined, eval, hem, hen, hep, heq, her, Interp.toInt?_cast] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
  · simp [rule5_nondegenerate, eval, Ok, Expr.varList, hen, Interp.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> rcases lt_or_ge kr 0 with hsr | hsr <;> simp_all
  · simp [rule5_nondegenerate, Defined, eval, hen, Interp.toInt?_cast]
    assumption
  · simp [rule5_nondegenerate, eval, Ok, Expr.varList, hen, hep, heq, her, Interp.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> rcases lt_or_ge kr 0 with hsr | hsr <;> simp_all
  · simp [rule5_nondegenerate, Defined, eval, hen, hep, heq, her, Interp.toInt?_cast]
    simp_all
  · simp [rule5_nondegenerate, eval, d, hm1, hem, hen, hsn1, hqn1, hep, heq, her, Interp.toInt?_cast]
    try field_simp
    try ring

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := rubi1136r5Nondeg_holds Interp.real Calc.real

theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := rubi1136r5Nondeg_holds Interp.complex Calc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.6 #4: rewriting as the same integral. -/
theorem rubi1136r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions
      rule4.body rule4.result
      rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule4_fractional_real : rule4.HoldsF .real :=
  rubi1136r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  rubi1136r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.6 #16: rewriting as the same integral. -/
theorem rubi1136r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body rule18.result
      rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule18_fractional_real : rule18.HoldsF .real :=
  rubi1136r16_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rubi1136r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: raising the exponent of `a + b x^n` for a positive integer `n`. -/
theorem rubi1136r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body
      rule13_nondegenerate.result rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨⟨⟨ha, -⟩, hn⟩, hr⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-((b * e + -(a * f)) * (a * g * n * (b * c + -(a * d)) * (p + 1))⁻¹))).add
    (h1.const_mul ((a * n * (b * c + -(a * d)) * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real :=
  rubi1136r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF .complex :=
  rubi1136r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #10: raising the exponent of `a + b x^n` and lowering that of `g x` for a positive integer `n`.
  -/
theorem rubi1136r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions
      rule12_nondegenerate.body
      rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule12_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, -, ⟨⟨hb, hn⟩, hr⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := Toolkit.lower_int (x := x) (m := m) K hg ((I.toInt?_eq _ _).1 hk)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.2.1
  have hMi := hM.mono fun x hx => K.defined_add_one hx
  obtain ⟨hgn, hgn0, hy0, -, hlow⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  have hgi := K.defined_add_neg_one hgn
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hMi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (P.pow g (n + -1) * (b * e + -(a * f)) * (b * n * (b * c + -(a * d)) * (p + 1))⁻¹)).add
    (h1.const_mul (-(P.pow g n * (b * n * (b * c + -(a * d)) * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one (m + -n) hX0, hlow, K.pow_add_neg_one n hg, K.pow_add_one p hA0, K.pow_add_one
    q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  rubi1136r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex :=
  rubi1136r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #14: lowering the exponent of `g x` for a positive integer `n`. -/
theorem rubi1136r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions
      rule16_nondegenerate.body
      rule16_nondegenerate.result rule16_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule16_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨hb, hd⟩, hs0⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := Toolkit.lower_int (x := x) (m := m) K hg ((I.toInt?_eq _ _).1 hk)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.2.1
  have hMi := hM.mono fun x hx => K.defined_add_one hx
  obtain ⟨hgn, hgn0, hy0, -, hlow⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  have hgi := K.defined_add_neg_one hgn
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hMi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (f * P.pow g (n + -1) * (b * d * (m + n * (p + q + 1) + 1))⁻¹)).add
    (h1.const_mul (-(P.pow g n * (b * d * (m + n * (p + q + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one (m + -n) hX0, hlow, K.pow_add_neg_one n hg, K.pow_add_one p hA0, K.pow_add_one
    q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize hs' : m + n * (p + q + 1) + 1 = s at hs0 ⊢
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs']
  ring

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real :=
  rubi1136r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule16_nondegenerate_fractional_complex : rule16_nondegenerate.HoldsF .complex :=
  rubi1136r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #15: raising the exponent of `g x` for a positive integer `n`. -/
theorem rubi1136r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body
      rule17_nondegenerate.result rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨⟨ha, hc⟩, -⟩, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := Toolkit.pow_scaled_monomial (x := x) (m := m) K hg ((I.toInt?_eq _ _).1 hk)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.1
  obtain ⟨hgn, hgn0, -, hup⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (e * (a * c * g * (m + 1))⁻¹)).add (h1.const_mul ((a * c * P.pow g n * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hup, K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real :=
  rubi1136r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF .complex :=
  rubi1136r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #5: the substitution `u = x^n` for `m = n - 1`. -/
theorem rubi1136r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
      rule5_nondegenerate.result rule5_nondegenerate.integrals
        rule5_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hm, hn0⟩ := hcs
  obtain rfl : m = n + -1 := by linear_combination hm
  obtain ⟨⟨⟨-, hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨⟨hN, ⟨K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    K.defined_affine_nhds hE.self_of_nhds⟩,
    fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert (hΦ.comp t (K.hasDerivAt_var hN.self_of_nhds)).const_mul n⁻¹ using 1
  · rfl
  rw [K.pow_add_neg_one n ht]
  field_simp

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi1136r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi1136r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.mul_right (.power K A hv (hc _
    (List.mem_of_getElem? (i := 0) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))

theorem rule7_fractional_real : CRule.HoldsF rule7 .real :=
  rule7_substF PowerCalc.real PowerAlg.real

theorem rule7_fractional_complex : CRule.HoldsF rule7 .complex :=
  rule7_substF PowerCalc.complex PowerAlg.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule21_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule21.x rule21.conditions rule21.body rule21.result
      rule21.integrals rule21.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .assoc' (.swap'
    (.inv_pow K A R hv) (.app2 _ (.app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow
    R))) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var
    rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var rfl) (by
    decide))))⟩

theorem rule21_fractional_real : CRule.HoldsF rule21 .real :=
  rule21_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule21_fractional_complex : CRule.HoldsF rule21 .complex :=
  rule21_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.reduction (derivative% rule11) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, Hg2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H13 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * g * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * b * g * (k1 : 𝕜) * (p + 1) = a * b * g * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1))
        ((L.root_of_pos _ Hg1).2)) (hn1)
  have hn3 : a * b * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * b * (k1 : 𝕜) * (p + 1) = a * b * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_of_pos _ Hg1).2)) (hn1)
  refine ⟨⟨⟨⟨H9, hp1.1, hp5.1⟩, hp1.1, hp8.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, H13⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_reduction Laws.real .real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_reduction Laws.complex .complex

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H1)
      (by ring) (rfl)
  have hp4 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hb1 : (g * x) ^ k1 = g ^ k1 * x ^ k1 := by
    rw [show g * x = g * x by ring, mul_zpow]
  have hp6 := L.shift (v := g * x) (e := m + (k1 : 𝕜)) (r := P.pow (g * x) m * (g ^ k1
      * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H11 H13 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * g * (m + 1) ≠ 0 := by
    rw [show a * g * (m + 1) = a * g * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * g ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * g ^ k1 * (m + 1) = g ^ k1 * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H1)) (H2)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, hp1.1, H11⟩, hp1.1, hp10.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hp1.1, H13⟩,
      hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize g ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_reduction Laws.real .real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_reduction Laws.complex .complex

/-- `rule15` where the denominators of the result are not zero. -/
def rule15_nondegenerate : CRule := {rule15 with
  id := rule15.id ++ "_nondegenerate"
  conditions := rule15.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.app2 .add
      (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q")))
      (.var "n")) (.int 1)) (.int 0)]}

theorem rule15_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
        rule15_nondegenerate.result rule15_nondegenerate.integrals := by
  refine L.reduction (derivative% rule15_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15_nondegenerate, rule15, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Hg2, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by ring) (rfl)
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H13 H15 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : m + p * (k1 : 𝕜) + q
      * (k1 : 𝕜) + (k1 : 𝕜) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : b * g * (m + (k1 : 𝕜) * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * g * (m + (k1 : 𝕜) * (p + q + 1) + 1) = b * g * (m + p * (k1 : 𝕜) + q
        * (k1 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H1)) (hn1)
  have hn3 : b * (m + (k1 : 𝕜) * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * (m + (k1 : 𝕜) * (p + q + 1) + 1) = b * (m + p * (k1 : 𝕜) + q
        * (k1 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨⟨⟨H11, hp1.1, H13⟩, hp1.1, hp8.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, H15⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hn4 : m + (k1 : 𝕜) * (p + q + 1) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + (k1 : 𝕜) * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
    rule15_nondegenerate_reduction Laws.real

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF .complex :=
    rule15_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_1_3_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_3_6.rule17_fractional_complex : OSR.Rubi.S1_1_3_6.rule17.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_6.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_6.rule17, OSR.Rubi.S1_1_3_6.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_6.rule17_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_6.rule17_fractional_real : OSR.Rubi.S1_1_3_6.rule17.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_6.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_6.rule17, OSR.Rubi.S1_1_3_6.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_6.rule17_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_6.rule17_real : OSR.Rubi.S1_1_3_6.rule17.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_6.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_6.rule17, OSR.Rubi.S1_1_3_6.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_6.rule17])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_6.rule17_nondegenerate_real

theorem OSR.Rubi.S1_1_3_6.rule5_complex : OSR.Rubi.S1_1_3_6.rule5.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_6.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_6.rule5, OSR.Rubi.S1_1_3_6.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_6.rule5_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_6.rule5_fractional_complex : OSR.Rubi.S1_1_3_6.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_6.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_6.rule5, OSR.Rubi.S1_1_3_6.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_6.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_6.rule5_fractional_real : OSR.Rubi.S1_1_3_6.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_6.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_6.rule5, OSR.Rubi.S1_1_3_6.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_6.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_6.rule5_real : OSR.Rubi.S1_1_3_6.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_6.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_6.rule5, OSR.Rubi.S1_1_3_6.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_6.rule5_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : P.pow x n ^ (k1 + k2 + k3) = P.pow x n ^ k1 * P.pow x n ^ k2 * P.pow x n ^ k3 := by
    rw [show k1 + k2 + k3 = k1 + k2 + k3 by ring, zpow_add₀ (L.pow_ne H12),
        zpow_add₀ (L.pow_ne H12)]
  have hp2 := L.shift₂ (v := x) (e := m + n * ((k1 : 𝕜) + (k2 : 𝕜) + (k3 : 𝕜))) (r := P.pow x m
      * (P.pow x n ^ k1 * P.pow x n ^ k2 * P.pow x n ^ k3)) 1 (k1 + k2 + k3) 0 H11 H12
      rfl (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp3 := L.int_pow (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hn2 : P.pow x n * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hp4 := L.int_pow (v := c + d * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k2) k2 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show c + d * P.pow x n = (P.pow x n * d + c) by ring, ])
  have hn3 : P.pow x n * f + e ≠ 0 := fun h => (L.pow.ne_zero _ _ H17) (by linear_combination h)
  have hp5 := L.int_pow (v := e + f * P.pow x n) (e := (k3 : 𝕜)) (r := (P.pow x n
      * f + e) ^ k3) k3 (L.pow.ne_zero _ _ H17)
      (by ring) (by
      rw [show e + f * P.pow x n = (P.pow x n * f + e) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H12)
  have hn4 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n
        * b + a)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H12))
  have hz2 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k1 = -k1 by ring, hz2])
  have hn5 : d + c * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show d + c * (P.pow x n)⁻¹ = ((P.pow x n
        * d + c)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn2) ((L.pow_ne H12))
  have hz3 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := d + c * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn5)
      (by ring) (by
      rw [show d + c * (P.pow x n)⁻¹ = (P.pow x n * d + c)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn6 : f + e * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show f + e * (P.pow x n)⁻¹ = ((P.pow x n
        * f + e)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn3) ((L.pow_ne H12))
  have hz4 : P.pow x n ^ (-k3) = (P.pow x n ^ k3)⁻¹ := zpow_shift (n := k3) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.int_pow (v := f + e * (P.pow x n)⁻¹) (e := (k3 : 𝕜)) (r := (P.pow x n
      * f + e) ^ k3 * (P.pow x n ^ k3)⁻¹) k3 (hn6)
      (by ring) (by
      rw [show f + e * (P.pow x n)⁻¹ = (P.pow x n * f + e)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k3 = -k3 by ring, hz4])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨⟨hp2.1, hp1.1, hp6.1⟩, hp1.1, hp7.1⟩, hp1.1, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H12))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H12))
  have hx4 : P.pow x n ^ k3 ≠ 0 := (zpow_ne_zero k3 (L.pow_ne H12))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize X2 ^ k2 = X4 at *
  generalize X2 ^ k3 = X5 at *
  generalize (X2 * b + a) ^ k1 = X6 at *
  generalize (X2 * d + c) ^ k2 = X7 at *
  generalize (X2 * f + e) ^ k3 = X8 at *
  field_simp

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_linear Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_linear Laws.complex

end

end OSR.Rubi.S1_1_3_6

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The result has f/g^n for the list's f/e^n, because (g x)^(m + n) = g^n x^n (g x)^m. -/
def rule19_corrected : CRule where
  id := "integration.rubi_1_1_3_6_r17_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f") (.pow (.pow (.var "g") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["g", "m", "a", "b", "n", "p", "c", "d", "q", "e", "f"]
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0))]
  priority := 840
  description := "RUBI 1.1.3.6 #17"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#17"

theorem rule19_corrected_linear [CharZero 𝕜] (L : Laws I P)
    (pos : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p) :
    AntiderivRecHoldsF I P "x" rule19_corrected.conditions rule19_corrected.body
      rule19_corrected.result rule19_corrected.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨⟨hm, hx, hp⟩, -, hq⟩, -⟩ := hF
  have hgx := L.pow.ne_zero _ _ hm
  have hn : P.powDefined (g * x) n := by
    rcases hc with ⟨k, rfl⟩ | hg
    · exact L.pow.int_defined _ k hgx
    · exact pos _ _ _ hg hx
  obtain ⟨hg, he⟩ := L.alg.mul_base g x n hc hn hx
  obtain ⟨hs, he'⟩ := L.alg.add _ _ _ hm hn
  have hg0 := L.pow_ne hg
  refine ⟨⟨⟨⟨hm, hx, hp⟩, hx, hq⟩, ⟨hs, hx, hp⟩, hx, hq⟩, ⟨hg, hg0⟩, ?_⟩
  rw [he', he]
  field_simp

theorem rule19_corrected_fractional_real : rule19_corrected.HoldsF .real :=
  rule19_corrected_linear Laws.real pos_mul_real

theorem rule19_corrected_fractional_complex : rule19_corrected.HoldsF .complex :=
  rule19_corrected_linear Laws.complex pos_mul_complex

/-- The result has f/g^n for the list's f/e^n, because (g x)^(m + n) = g^n x^n (g x)^m. -/
def rule20_corrected : CRule where
  id := "integration.rubi_1_1_3_6_r18_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f") (.pow (.pow (.var "g") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["g", "m", "a", "b", "n", "p", "c", "d", "q", "e", "f", "r"]
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0))]
  priority := 850
  description := "RUBI 1.1.3.6 #18"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#18"

theorem rule20_corrected_linear [CharZero 𝕜] (L : Laws I P)
    (pos : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p) :
    AntiderivRecHoldsF I P "x" rule20_corrected.conditions rule20_corrected.body
      rule20_corrected.result rule20_corrected.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨⟨⟨hm, hx, hp⟩, -, hq⟩, -, hr⟩ := hF
  have hgx := L.pow.ne_zero _ _ hm
  have hn : P.powDefined (g * x) n := by
    rcases hc with ⟨k, rfl⟩ | hg
    · exact L.pow.int_defined _ k hgx
    · exact pos _ _ _ hg hx
  obtain ⟨hg, he⟩ := L.alg.mul_base g x n hc hn hx
  obtain ⟨hs, he'⟩ := L.alg.add _ _ _ hm hn
  have hg0 := L.pow_ne hg
  have hE := L.pow.ne_zero _ _ hr
  have hr1 := L.shift 1 (-1) hr rfl (e := r + -1 * 1) (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨⟨hm, hx, hp⟩, hx, hq⟩, hx, hr1.1⟩, ⟨⟨hs, hx, hp⟩, hx, hq⟩, hx, hr1.1⟩, ⟨hg, hg0⟩, ?_⟩
  rw [he', he, hr1.2, zpow_one, zpow_neg_one]
  linear_combination (P.pow (g * x) m * P.pow (a + b * P.pow x n) p * P.pow (c + d * P.pow x n) q *
    P.pow (e + f * P.pow x n) r) * (mul_inv_cancel₀ hE +
      f * P.pow x n * (e + f * P.pow x n)⁻¹ * mul_inv_cancel₀ hg0)

theorem rule20_corrected_fractional_real : rule20_corrected.HoldsF .real :=
  rule20_corrected_linear Laws.real pos_mul_real

theorem rule20_corrected_fractional_complex : rule20_corrected.HoldsF .complex :=
  rule20_corrected_linear Laws.complex pos_mul_complex

end

end OSR.Rubi.S1_1_3_6
