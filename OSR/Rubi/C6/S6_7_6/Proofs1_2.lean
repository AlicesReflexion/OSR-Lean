module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C6.S6_7_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.Hyperbolic
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_6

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
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

def next2Rubi676Basic_slope {f : ℝ → ℝ} {u t : ℝ} (_ : HasDerivAt f u t) : ℝ := u

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_6_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_6_7_6_r6_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 9822
  description := "RUBI 6.7.6 #6"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:6" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#6"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

set_option maxHeartbeats 1000000 in
theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  refine Next2Rubi676.direct _ (leftTerm rule6_nondegenerate.result) (rule6_nondegenerate.integrals[0]!.2) (lastCoefficient rule6_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have ep := hc (.eq (.var "p") (.int 1)) (by simp [rule6_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval] at ep
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rule6_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g2 := hc (.ne (.app2 .mul (.var "b") (.var "n")) (.int 0)) (by simp [rule6_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g2
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * env "n")) ≠ 0 := by trigSimp [mul_eq_zero] at g2 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule6_nondegenerate.body) :
      (n < 0 → (Interp.real.fn .sech (env "a"+env "b"*v)) ≠ 0) := by
    trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : n < 0 → (Interp.real.fn .sech (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (Interp.real.fn .sech (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ n := by
      by_cases hk : n<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := Next2Rubi676.powerDeriv (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (Next2Rubi676.sechDeriv _).comp t (Toolkit.hasDerivAt_real_linear (env "a") (env "b") t)
    have dv := Next2Rubi676.powerDeriv df n valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const ((env "b" * env "n"))⁻¹
    refine ⟨next2Rubi676Basic_slope dp, ?_, ?_⟩
    · trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope] at dp ⊢
      exact dp
    · trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope]
      have nz : (Interp.real.fn .sech (env "a"+env "b"*t)) ≠ 0 := by
        change (1 / Real.cosh (env "a"+env "b"*t)) ≠ 0
        exact div_ne_zero one_ne_zero (Real.cosh_pos _).ne'
      have step : (Interp.real.fn .sech (env "a"+env "b"*t))^n = (Interp.real.fn .sech (env "a"+env "b"*t))^(n-1)*(Interp.real.fn .sech (env "a"+env "b"*t)) := by
        simpa only [show n-1+1=n by omega] using consecutive (Interp.real.fn .sech (env "a"+env "b"*t)) (n-1) (Or.inl nz)
      simp only [← em, ← en, step]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_6_r7 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_6_7_6_r7_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 9823
  description := "RUBI 6.7.6 #7"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:7" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#7"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

set_option maxHeartbeats 1000000 in
theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  refine Next2Rubi676.direct _ (leftTerm rule7_nondegenerate.result) (rule7_nondegenerate.integrals[0]!.2) (lastCoefficient rule7_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have ep := hc (.eq (.var "p") (.int 1)) (by simp [rule7_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval] at ep
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rule7_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g2 := hc (.ne (.app2 .mul (.var "b") (.var "n")) (.int 0)) (by simp [rule7_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g2
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * env "n")) ≠ 0 := by trigSimp [mul_eq_zero] at g2 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule7_nondegenerate.body) :
      (n < 0 → (Interp.real.fn .csch (env "a"+env "b"*v)) ≠ 0) ∧ Real.sinh (env "a"+env "b"*v) ≠ 0 := by
    change (n < 0 → (Interp.real.fn .csch (env "a"+env "b"*v)) ≠ 0) ∧ Interp.real.fnDefined .csch (env "a"+env "b"*v)
    trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "a"+env "b"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : n < 0 → (Interp.real.fn .csch (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (Interp.real.fn .csch (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ n := by
      by_cases hk : n<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := Next2Rubi676.powerDeriv (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (Next2Rubi676.cschDeriv pole).comp t (Toolkit.hasDerivAt_real_linear (env "a") (env "b") t)
    have dv := Next2Rubi676.powerDeriv df n valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const ((env "b" * env "n"))⁻¹
    refine ⟨next2Rubi676Basic_slope dp, ?_, ?_⟩
    · trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope] at dp ⊢
      exact dp
    · trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope]
      have nz : (Interp.real.fn .csch (env "a"+env "b"*t)) ≠ 0 := by
        change (1 / Real.sinh (env "a"+env "b"*t)) ≠ 0
        exact div_ne_zero one_ne_zero pole
      have step : (Interp.real.fn .csch (env "a"+env "b"*t))^n = (Interp.real.fn .csch (env "a"+env "b"*t))^(n-1)*(Interp.real.fn .csch (env "a"+env "b"*t)) := by
        simpa only [show n-1+1=n by omega] using consecutive (Interp.real.fn .csch (env "a"+env "b"*t)) (n-1) (Or.inl nz)
      simp only [← em, ← en, step]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_6_r8 with non-degeneracy conditions (numerically checked) -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_6_7_6_r8_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9824
  description := "RUBI 6.7.6 #8"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:8" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#8"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

set_option maxHeartbeats 1000000 in
theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real := by
  refine Next2Rubi676.direct _ (leftTerm rule8_nondegenerate.result) (rule8_nondegenerate.integrals[0]!.2) (lastCoefficient rule8_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rule8_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule8_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule8_nondegenerate.body) :
      (n < 0 → (Interp.real.fn .tanh (env "a"+env "b"*v)) ≠ 0) := by
    trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : (n+1) < 0 → (Interp.real.fn .tanh (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (Interp.real.fn .tanh (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := Next2Rubi676.powerDeriv (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (Next2Rubi676.tanhDeriv _).comp t (Toolkit.hasDerivAt_real_linear (env "a") (env "b") t)
    have dv := Next2Rubi676.powerDeriv df (n+1) valid
    have dp := (du.mul dv).mul_const ((env "b" * (env "n" + (1))))⁻¹
    refine ⟨next2Rubi676Basic_slope dp, ?_, ?_⟩
    · trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope] at dp ⊢
      exact dp
    · trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_6_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_6_7_6_r9_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9825
  description := "RUBI 6.7.6 #9"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:9" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#9"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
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

set_option maxHeartbeats 1000000 in
theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  refine Next2Rubi676.direct _ (leftTerm rule9_nondegenerate.result) (rule9_nondegenerate.integrals[0]!.2) (lastCoefficient rule9_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rule9_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule9_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule9_nondegenerate.body) :
      (n < 0 → (Interp.real.fn .coth (env "a"+env "b"*v)) ≠ 0) ∧ Real.sinh (env "a"+env "b"*v) ≠ 0 := by
    change (n < 0 → (Interp.real.fn .coth (env "a"+env "b"*v)) ≠ 0) ∧ Interp.real.fnDefined .csch (env "a"+env "b"*v)
    trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "a"+env "b"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : (n+1) < 0 → (Interp.real.fn .coth (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (Interp.real.fn .coth (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := Next2Rubi676.powerDeriv (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (Next2Rubi676.cothDeriv pole).comp t (Toolkit.hasDerivAt_real_linear (env "a") (env "b") t)
    have dv := Next2Rubi676.powerDeriv df (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const ((env "b" * (env "n" + (1))))⁻¹
    refine ⟨next2Rubi676Basic_slope dp, ?_, ?_⟩
    · trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope] at dp ⊢
      exact dp
    · trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope]
      simp only [← em, ← en]
      field_simp [denominator]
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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.6 #6: lowering `m` by 1. -/
theorem rubi676r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body rule6_nondegenerate.result
      rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tanh_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.hasDerivAt_interp_sech fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow ((I.fn Op1.cosh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi676r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi676r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #7: lowering `m` by 1. -/
theorem rubi676r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body rule7_nondegenerate.result
      rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.hasDerivAt_interp_csch fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow ((I.fn Op1.sinh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi676r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi676r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #8: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi676r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.tanh (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.tanh (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.tanh_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.tanh (a + b * t)) (n + 1) = P.pow (I.fn Op1.tanh (a + b * t)) n *
    (I.fn Op1.tanh (a + b * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi676r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  rubi676r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #9: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi676r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.coth (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.coth (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.coth_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.coth (a + b * t)) (n + 1) = P.pow (I.fn Op1.coth (a + b * t)) n *
    (I.fn Op1.coth (a + b * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi676r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  rubi676r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

end OSR.Rubi.S6_7_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S6_7_6.rule6_fractional_complex : OSR.Rubi.S6_7_6.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_6.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule6, OSR.Rubi.S6_7_6.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule6])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_7_6.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_6.rule6_fractional_real : OSR.Rubi.S6_7_6.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_6.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule6, OSR.Rubi.S6_7_6.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule6])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_6.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_6.rule6_real : OSR.Rubi.S6_7_6.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_6.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule6, OSR.Rubi.S6_7_6.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule6])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_6.rule6_nondegenerate_real

theorem OSR.Rubi.S6_7_6.rule7_fractional_complex : OSR.Rubi.S6_7_6.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_6.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule7, OSR.Rubi.S6_7_6.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule7])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_7_6.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_6.rule7_fractional_real : OSR.Rubi.S6_7_6.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_6.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule7, OSR.Rubi.S6_7_6.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule7])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_6.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_6.rule7_real : OSR.Rubi.S6_7_6.rule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_6.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule7, OSR.Rubi.S6_7_6.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule7])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_6.rule7_nondegenerate_real

theorem OSR.Rubi.S6_7_6.rule8_listRule8_fractional_complex : OSR.Rubi.S6_7_6.rule8_listRule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_6.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule8_listRule8, OSR.Rubi.S6_7_6.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_6.rule8_listRule8])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule8_listRule8])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule8_listRule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_7_6.rule8_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_6.rule8_listRule8_fractional_real : OSR.Rubi.S6_7_6.rule8_listRule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_6.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule8_listRule8, OSR.Rubi.S6_7_6.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_6.rule8_listRule8])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule8_listRule8])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule8_listRule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_6.rule8_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_6.rule8_listRule8_real : OSR.Rubi.S6_7_6.rule8_listRule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_6.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule8_listRule8, OSR.Rubi.S6_7_6.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_6.rule8_listRule8])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule8_listRule8])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule8_listRule8])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_6.rule8_nondegenerate_real

theorem OSR.Rubi.S6_7_6.rule9_fractional_complex : OSR.Rubi.S6_7_6.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_7_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule9, OSR.Rubi.S6_7_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_6.rule9])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule9])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_7_6.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_7_6.rule9_fractional_real : OSR.Rubi.S6_7_6.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule9, OSR.Rubi.S6_7_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_6.rule9])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule9])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_6.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_6.rule9_real : OSR.Rubi.S6_7_6.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_6.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_6.rule9, OSR.Rubi.S6_7_6.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S6_7_6.rule9])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule9])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_6.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_6.rule9_nondegenerate_real
