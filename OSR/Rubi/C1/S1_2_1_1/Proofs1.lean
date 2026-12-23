module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1.Lemmas
public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_1

section
open OSR OSR.Calculus

def rule1_nondegenerate : CRule := {rule1 with
  id := rule1.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r1211c1Nondeg_weighted (I : Interp K) :
    WeightedStep I rule1_nondegenerate.conditions rule1_nondegenerate.body rule1_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rule1_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule1_nondegenerate,rule1,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at rel
  have guard := gs rule1_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule1_nondegenerate,rule1,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,Cond.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule1_nondegenerate,rule1,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rule1_nondegenerate,rule1,weightedEnv,_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient,Defined,eval,im,i2,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") (z) jp (by linear_combination rel) branch (by grind)
  grind

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient) (by decide) (r1211c1Nondeg_weighted _)

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex := scaled (C:=_root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient) (by decide) (r1211c1Nondeg_weighted _)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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

/-- rubi_1_2_1_1_r5 with NeQ[Multiply[2, c, Add[Multiply[2, p], 1]], 0] (numerically checked) -/
def listRule5_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_1_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 4) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0)]
  priority := 9021
  description := "rubi_1_2_1_1_r5 with NeQ[Multiply[2, c, Add[Multiply[2, p], 1]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#5"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.1 #3 when 2 c (2 p + 1) ≠ 0 -/
def listRule3_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_1_r3_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:3"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0)]
  priority := 7140
  description := "RUBI 1.2.1.1 #3 when 2 c (2 p + 1) ≠ 0"
  provenance := S1.Helpers.integrationRec41_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.1 #3** with `2 c (2 p + 1) ≠ 0`. -/
theorem rubi1211r3Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule3_nondegenerate.conditions listRule3_nondegenerate.body
      listRule3_nondegenerate.result := by
  intro env hc t hF
  have hK : 2 * env "c" * (2 * env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0)) (by simp [listRule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq : env "b" ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule3_nondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule3_nondegenerate.body ↔
      (q < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w
    simp [listRule3_nondegenerate, Defined, eval, hkp, Toolkit.toInt_two]
  have hDG : ∀ w, Defined I (Function.update env "x" w) listRule3_nondegenerate.result ↔
      (q < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w
    simp [listRule3_nondegenerate, Defined, eval, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two, hK]
  have hE : ∀ w, eval I (Function.update env "x" w) listRule3_nondegenerate.result =
      (env "b" + 2 * env "c" * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ q *
        (2 * env "c" * (2 * env "p" + 1))⁻¹ := by
    intro w
    simp [listRule3_nondegenerate, eval, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two]
  have hEF : eval I (Function.update env "x" t) listRule3_nondegenerate.body =
      (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
    simp [listRule3_nondegenerate, eval, hkp, Toolkit.toInt_two]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 ((hD w).1 hw)
  · have hne : env "a" + env "b" * t + env "c" * t ^ 2 ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have key : (q : 𝕜) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) *
        (env "a" + env "b" * t + env "c" * t ^ 2) =
          (q : 𝕜) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      rcases em (q = 0) with h0 | h0
      · subst h0
        simp
      · have hx1 : env "a" + env "b" * t + env "c" * t ^ 2 ≠ 0 ∨ 0 ≤ q - 1 := by
          by_cases h : q < 0
          · exact Or.inl (ht h)
          · exact Or.inr (by omega)
        rw [show (env "a" + env "b" * t + env "c" * t ^ 2) ^ q =
            (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) *
              (env "a" + env "b" * t + env "c" * t ^ 2) by
          rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]]
        ring
    rw [hEF, show (fun w => eval I (Function.update env "x" w) listRule3_nondegenerate.result) =
        fun w => (env "b" + 2 * env "c" * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ q *
          (2 * env "c" * (2 * env "p" + 1))⁻¹ from funext hE]
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine (((((hasDerivAt_id' t).const_mul (2 * env "c")).const_add (env "b")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow q _ hne) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) = R at key ⊢
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = V at key ⊢
    rw [hp] at hK ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hK]
    linear_combination (4 * env "c") * key + ((q : 𝕜) * R) * heq

theorem listRule3_nondegenerate_real : listRule3_nondegenerate.Holds .real :=
  rubi1211r3Nondeg_holds Interp.real

theorem listRule3_nondegenerate_complex : listRule3_nondegenerate.Holds .complex :=
  rubi1211r3Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.1 #5** with `2 c (2 p + 1) ≠ 0` and `p > 0`: `(b + 2 c x)² - (b² - 4 a c) = 4 c (a + b x + c x²)`. -/
theorem rubi1211r5Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule5_nondegenerate.conditions listRule5_nondegenerate.body listRule5_nondegenerate.result listRule5_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (2 * env "c" * (2 * env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0)) (by simp [listRule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [listRule5_nondegenerate])
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule5_nondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, e3, e4, e5, Toolkit.toInt_two]
      first | done | (intro h; omega) | omega
  · exact Eventually.of_forall fun w => by
      simp [listRule5_nondegenerate, Defined, eval, recEnv, hkp, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact ⟨⟨fun h' => absurd h' (by omega), hW'⟩, hW'⟩ | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | tauto
  · simp only [listRule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1)) t := by
      convert hΦ using 1
      simp [eval, e3, e4, e5, Toolkit.toInt_two]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule5_nondegenerate.body = (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [listRule5_nondegenerate, eval, hkp, Toolkit.toInt_two]
    set u := (2 * env "c" * (2 * env "p" + 1))⁻¹ with hu_def
    have hU : (2 * env "c" * (2 * env "p" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (listRule5_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule5_nondegenerate.result) =
        fun w => (env "b" + 2 * env "c" * w) * u * (env "a" + env "b" * w + env "c" * w ^ 2) ^ q + -1 * env "p" * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") * u * Φ "I1" w := by
      funext w
      simp [listRule5_nondegenerate, eval, recEnv, hkp, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; done) | (norm_num; ring) | ring | (funext w; simp only [id]; ring) | (funext w; simp only [id])
    have hN : HasDerivAt (fun w => env "b" + 2 * env "c" * w) (2 * env "c") t := by
      have := ((hasDerivAt_id' t).const_mul (2 * env "c")).const_add (env "b")
      convert this using 1 <;> first | (norm_num; done) | (norm_num; ring) | ring | (funext w; simp only [id]; ring) | (funext w; simp only [id])
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have hYA : (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) * (env "a" + env "b" * t + env "c" * t ^ 2) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYA]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) = Y
    clear_value u
    simp only [hp] at hU ⊢
    push_cast
    linear_combination (Y * (env "a" + env "b" * t + env "c" * t ^ 2)) * hU

theorem listRule5_nondegenerate_real : listRule5_nondegenerate.Holds .real :=
  rubi1211r5Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule5_nondegenerate_complex : listRule5_nondegenerate.Holds .complex :=
  rubi1211r5Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

/-- 1.2.1.1 #20 fails over `ℝ` at `b = 2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule20_fractional_counterexample_real : ¬rule20.HoldsF .real := by
  intro h
  have hΦ := Toolkit.substitution_integral_defined rule20 h
    (fun s => if s = "b" then 2 else 1)
    (by real_defined [rule20, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule20, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational, Toolkit.real_pow_four
        v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule20, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.1 #13: rewriting as the same integral. -/
theorem r1211c13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule13_fractional_real : rule13.HoldsF .real :=
  r1211c13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  r1211c13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.1.1 #6: closed form. -/
theorem rubi1211r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" rule16.conditions
      rule16.body rule16.result := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬b ^ 2 + -(4 * a * c) = 0 ∧ ¬I.root (a + b * x + c * x ^ 2) 2 = 0 ∨
    P.powDefined ((b ^ 2 + (-(4 * a * c))) * I.root (a + b * x + c * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    have hbc1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    exact Or.inl (by grind)
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (((chain (f := fun v => a + b * v + c * v ^ 2) (ic.root _ hba.self_of_nhds hbb0)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).const_mul _).fun_inv
    (by grind))).fun_neg).congr_deriv ?_
  clear hba hbb hbc
  generalize I.root (a + b * t + c * t ^ 2) 2 = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  have hbc_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule16_fractional_real : rule16.HoldsF .real :=
  rubi1211r6_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  rubi1211r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.1.1 c4: `(b x + c x²)^p = x^p (b + c x)^p` for an integer `p`. -/
theorem rule4_fractional_real : rule4.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule4.conditions
    rule4.body rule4.result
      rule4.integrals
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff] at *
  obtain ⟨k, hk⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  subst hk
  have hU : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ b + c * x ≠ 0 := hF.mono fun x h => by
    have h : b * x + c * x ^ 2 ≠ 0 := by rcases h with h | h; exacts [h.ne', h.1]
    rw [show b * x + c * x ^ 2 = x * (b + c * x) by ring] at h
    exact mul_ne_zero_iff.1 h
  refine ⟨⟨hU.mono fun x h => Or.inr ⟨h.1, k, rfl⟩, hU.mono fun x h => Or.inr ⟨h.2, k, rfl⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  simp only [Real.rpow_intCast]
  rw [← mul_zpow]
  ring_nf

end

section
open OSR OSR.Calculus

/-- `r1211c17` with the condition `b^2 - 4 a c ≠ 0`. -/
def rule17_nondegenerate : CRule :=
  { Toolkit.r1211c17 with
    id := Toolkit.r1211c17.id ++ "_nondegenerate"
    conditions := Toolkit.r1211c17.conditions ++ [.ne (.app2 .add (.pow (.var "b")
      (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.1 #17: raising `p` by 1. -/
theorem r1211c17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body
        rule17_nondegenerate.result
      rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, Toolkit.r1211c17, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real :=
  r1211c17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF .complex
  :=
  r1211c17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule25_fractional_real : CRule.HoldsF rule25 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule25_fractional_complex : CRule.HoldsF rule25 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule14` where the denominators of the result are not zero. -/
def rule14_nondegenerate : CRule := {rule14 with
  id := rule14.id ++ "_nondegenerate"
  conditions := rule14.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

theorem rule14_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
        rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  refine L.reduction (derivative% rule14_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14_nondegenerate, rule14, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, H2, H3⟩ := hc
  have hp1 := L.int_pow (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ hF)
      (by ring) (rfl)
  have hz1 : (a + b * x + c * x ^ 2) ^ (k1 + 1) = (a + b * x + c * x ^ 2) ^ k1 * (a + b * x + c
      * x ^ 2) := zpow_shift (n := k1) (L.pow.ne_zero _ _ hF) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜) + 1) (r := (a + b * x + c
      * x ^ 2) ^ k1 * (a + b * x + c * x ^ 2)) (k1 + 1) ((L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜) + 1 + -1) (r := (a + b
      * x + c * x ^ 2) ^ k1) k1 ((L.pow.ne_zero _ _ hF))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : ((k1 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show ((k1 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * ((k1 : 𝕜) + 1) * (4 * a
        * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨hp2.1, ⟨⟨hp2.1, hn3⟩, hn3⟩, ?_⟩
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize (a + b * x + c * x ^ 2) ^ k1 = X1 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
    rule14_nondegenerate_reduction Laws.real .real

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
    rule14_nondegenerate_reduction Laws.complex .complex

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨Hg1, -, H1, H2⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 2 * p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : 2 * c * (2 * p + 1) ≠ 0 := by
    rw [show 2 * c * (2 * p + 1) = 2 * c * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ hF)
  have hn3 : 2 * p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule15_fractional_real : rule15.HoldsF .real := rule15_reduction Laws.real .real

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_1_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_1.rule1_complex : OSR.Rubi.S1_2_1_1.rule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_1.rule1_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S1_2_1_1.rule1, OSR.Rubi.S1_2_1_1.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.rule1])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_1_1.rule1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.rule1])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_1.rule1_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_1.rule1_real : OSR.Rubi.S1_2_1_1.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_1.rule1_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S1_2_1_1.rule1, OSR.Rubi.S1_2_1_1.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.rule1])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_1_1.rule1])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.rule1])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_1.rule1_nondegenerate_real

theorem OSR.Rubi.S1_2_1_1.listRule3_complex : OSR.Rubi.S1_2_1_1.listRule3.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_1.listRule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_1.listRule3, OSR.Rubi.S1_2_1_1.listRule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule3])
      have h1 := h (.ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_2_1_1.listRule3])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule3])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_1.listRule3_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_1.listRule3_real : OSR.Rubi.S1_2_1_1.listRule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_1.listRule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_1.listRule3, OSR.Rubi.S1_2_1_1.listRule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule3])
      have h1 := h (.ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_2_1_1.listRule3])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule3])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_1.listRule3_nondegenerate_real

theorem OSR.Rubi.S1_2_1_1.listRule5_complex : OSR.Rubi.S1_2_1_1.listRule5.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_1.listRule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_1.listRule5, OSR.Rubi.S1_2_1_1.listRule5_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule5])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule5])
      have h2 := h (.int (.app2 .mul (.int 4) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_1.listRule5])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_1.listRule5_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_1.listRule5_real : OSR.Rubi.S1_2_1_1.listRule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_1.listRule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_1.listRule5, OSR.Rubi.S1_2_1_1.listRule5_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule5])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule5])
      have h2 := h (.int (.app2 .mul (.int 4) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_1.listRule5])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_1.listRule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_1.listRule5_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- Rubi 4.17.3.0 1.2.1.1 #7, with b^2 - 4 a c ≥ 0. -/
def rule7_nondegenerate : CRule where
  id := "integration.release4173_1_2_1_1_r7_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 201474
  description := "Rubi 4.17.3.0 1.2.1.1 #7"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#7"

theorem rule7_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, Hg1⟩ := hc
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hF)
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn3 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn4 : (b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) * (b
      * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) ≠ 0 := by
    rw [show (b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) * (b
        * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) = (1 / 4) * (b + 2 * c
        * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a
        * c) 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨⟨(L.root_of_nonneg _ Hg1), (L.root_of_nonneg _ Hg1)⟩, hn4⟩, ?_⟩
  have hn5 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real := rule7_nondegenerate_linear Laws.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex := rule7_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule5_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule5.conditions listRule5.body listRule5.result
        listRule5.integrals := by
  refine L.reduction (derivative% listRule5) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, ⟨k1, hi1⟩, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 4 := by linear_combination (1 / 4) * hi1
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜) / 4 + -1) (r := P.pow
      (a + b * x + c * x ^ 2) ((k1 : 𝕜) / 4) * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜) / 4 + -1 * 1) (r := P.pow
      (a + b * x + c * x ^ 2) ((k1 : 𝕜) / 4) * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 3 2 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : 2 * c * (2 * ((k1 : 𝕜) / 4) + 1) ≠ 0 := by
    rw [show 2 * c * (2 * ((k1 : 𝕜) / 4) + 1) = c * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ hF)
  have hn3 : 2 * ((k1 : 𝕜) / 4) + 1 ≠ 0 := by
    rw [show 2 * ((k1 : 𝕜) / 4) + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (a + b * x + c * x ^ 2) ((k1 : 𝕜) / 4) = X1 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * ((k1 : 𝕜) / 4) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule5_fractional_real : listRule5.HoldsF .real := listRule5_reduction Laws.real .real

theorem listRule5_fractional_complex : listRule5.HoldsF .complex :=
    listRule5_reduction Laws.complex .complex

theorem listRule3_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule3.conditions listRule3.body listRule3.result
        listRule3.integrals := by
  refine L.reduction (derivative% listRule3) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H4)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) (e := p + -1) (r := P.pow
      (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p * (-b ^ 2 /
      ((-1) * 4 * c) + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn2 : 2 * p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination (1 / 2) * h)
  have hn3 : 2 * c * (2 * p + 1) ≠ 0 := by
    rw [show 2 * c * (2 * p + 1) = 2 * c * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)
  refine ⟨⟨hF, hn3⟩, ?_⟩
  have hx1 : -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ hF)
  have hn4 : 2 * p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule3_fractional_real : listRule3.HoldsF .real :=
    (listRule3_reduction Laws.real).noIntegrals

theorem listRule3_fractional_complex : listRule3.HoldsF .complex :=
    (listRule3_reduction Laws.complex).noIntegrals

end

end OSR.Rubi.S1_2_1_1
