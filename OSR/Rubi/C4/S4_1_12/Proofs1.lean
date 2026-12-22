module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4_1_12.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_12

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_12_r11_x with non-degeneracy conditions (numerically checked) -/
def rule11_xNondegenerate : CRule where
  id := "integration.rubi_4_1_12_r11_x_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.app2 .mul (.var "n") (.var "f")) (.int 0)]
  priority := 19039
  description := "RUBI 4.1.12 #11"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#11"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule11_xNondegenerate_real : rule11_xNondegenerate.Holds .real := by
  apply chain rule11_xNondegenerate.body (rule11_xNondegenerate.integrals[0]!).2 (rule11_xNondegenerate.substs[0]!).2
    (coefficient rule11_xNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule11_xNondegenerate.conditions[0]! ∈ rule11_xNondegenerate.conditions by simp [rule11_xNondegenerate])
  rnorm [rule11_xNondegenerate, Cond.Holds, Defined, eval, Interp.real, i2,im] at g0
  have g1 := hc _ (show rule11_xNondegenerate.conditions[1]! ∈ rule11_xNondegenerate.conditions by simp [rule11_xNondegenerate])
  rnorm [rule11_xNondegenerate, Cond.Holds, Defined, eval, Interp.real, i2,im] at g1
  have g2 := hc _ (show rule11_xNondegenerate.conditions[2]! ∈ rule11_xNondegenerate.conditions by simp [rule11_xNondegenerate])
  rnorm [rule11_xNondegenerate, Cond.Holds, Defined, eval, Interp.real, i2,im] at g2
  have g3 := hc _ (show rule11_xNondegenerate.conditions[3]! ∈ rule11_xNondegenerate.conditions by simp [rule11_xNondegenerate])
  rnorm [rule11_xNondegenerate, Cond.Holds, Defined, eval, Interp.real, i2,im] at g3
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have in2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ht := hF.self_of_nhds
  rnorm [rule11_xNondegenerate, Defined, eval, Interp.real] at ht
  obtain ⟨⟨k,hk,dk⟩,_⟩ := ht
  obtain ⟨p,hp⟩ := g0
  obtain ⟨_,j,hj⟩ := g2
  have hN := (intValue?_eq _ _).mp hk
  have hP := (intValue?_eq _ _).mp hp
  have hJ := (intValue?_eq _ _).mp hj
  have kp : 0 < p := by rw [hP] at g1; exact_mod_cast g1
  have hmul : k*j=1 := by
    exact_mod_cast (show (k:ℝ)*(j:ℝ)=1 by rw [←hN,←hJ]; field_simp)
  have unit : k=1 ∨ k= -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmul
  rcases unit with rfl | rfl
  · have h : env "n"=1 := by simpa using hN
    rnorm [rule11_xNondegenerate, coefficient, Defined, eval, Interp.real, im, hp, h, i1, iz, in2, kp.not_gt]
    refine ⟨g3.2, _, (hasDerivAt_id' t).const_mul (env "f"), ?_⟩
    field_simp [g3.2]
  · have h : env "n"= -1 := by simpa using hN
    have d := (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")).inv (dk (by decide))
    have near := continuousAt_id.eventually_ne (inv_ne_zero (dk (by decide)))
    rnorm [rule11_xNondegenerate, coefficient, Defined, eval, Interp.real, im, hp, h, i1, iz, in2, kp.not_gt]
    have nz := dk (by decide)
    have hnear := (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne nz
    refine ⟨g3.2, hnear, near, _, d, ?_⟩
    generalize (env "a"+env "b"*Real.sin (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = P
    generalize (env "a"+env "b"*Real.cos (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = Q
    generalize env "e"+env "f"*t = W at nz ⊢
    field_simp [g3.2,nz]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_12_r12 with non-degeneracy conditions (numerically checked) -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r12_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:12"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.app2 .mul (.var "n") (.var "f")) (.int 0)]
  priority := 19679
  description := "RUBI 4.1.12 #12"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:12" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#12"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real := by
  apply chain rule12_nondegenerate.body (rule12_nondegenerate.integrals[0]!).2 (rule12_nondegenerate.substs[0]!).2
    (coefficient rule12_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule12_nondegenerate.conditions[0]! ∈ rule12_nondegenerate.conditions by simp [rule12_nondegenerate])
  rnorm [rule12_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2,im] at g0
  have g1 := hc _ (show rule12_nondegenerate.conditions[1]! ∈ rule12_nondegenerate.conditions by simp [rule12_nondegenerate])
  rnorm [rule12_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2,im] at g1
  have g2 := hc _ (show rule12_nondegenerate.conditions[2]! ∈ rule12_nondegenerate.conditions by simp [rule12_nondegenerate])
  rnorm [rule12_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2,im] at g2
  have g3 := hc _ (show rule12_nondegenerate.conditions[3]! ∈ rule12_nondegenerate.conditions by simp [rule12_nondegenerate])
  rnorm [rule12_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2,im] at g3
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have in2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ht := hF.self_of_nhds
  rnorm [rule12_nondegenerate, Defined, eval, Interp.real] at ht
  obtain ⟨⟨k,hk,dk⟩,_⟩ := ht
  obtain ⟨p,hp⟩ := g0
  obtain ⟨_,j,hj⟩ := g2
  have hN := (intValue?_eq _ _).mp hk
  have hP := (intValue?_eq _ _).mp hp
  have hJ := (intValue?_eq _ _).mp hj
  have kp : 0 < p := by rw [hP] at g1; exact_mod_cast g1
  have hmul : k*j=1 := by
    exact_mod_cast (show (k:ℝ)*(j:ℝ)=1 by rw [←hN,←hJ]; field_simp)
  have unit : k=1 ∨ k= -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmul
  rcases unit with rfl | rfl
  · have h : env "n"=1 := by simpa using hN
    rnorm [rule12_nondegenerate, coefficient, Defined, eval, Interp.real, im, hp, h, i1, iz, in2, kp.not_gt]
    refine ⟨g3.2, _, (hasDerivAt_id' t).const_mul (env "f"), ?_⟩
    field_simp [g3.2]
  · have h : env "n"= -1 := by simpa using hN
    have d := (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")).inv (dk (by decide))
    have near := continuousAt_id.eventually_ne (inv_ne_zero (dk (by decide)))
    rnorm [rule12_nondegenerate, coefficient, Defined, eval, Interp.real, im, hp, h, i1, iz, in2, kp.not_gt]
    have nz := dk (by decide)
    have hnear := (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne nz
    refine ⟨g3.2, hnear, near, _, d, ?_⟩
    generalize (env "a"+env "b"*Real.sin (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = P
    generalize (env "a"+env "b"*Real.cos (env "c"+env "d"*(env "e"+env "f"*t)⁻¹))^p = Q
    generalize env "e"+env "f"*t = W at nz ⊢
    field_simp [g3.2,nz]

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

/-- integration.rubi_4_1_12_r10 with non-degeneracy conditions (numerically checked) -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r10_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .eq (.var "n") (.int (-2)),
    .ne (.var "f") (.int 0)]
  priority := 19103
  description := "RUBI 4.1.12 #10"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:10" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#10"

/-- integration.rubi_4_1_12_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r9_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .eq (.var "n") (.int (-2)),
    .ne (.var "f") (.int 0)]
  priority := 19357
  description := "RUBI 4.1.12 #9"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:9" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#9"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The addition formula proves `rule3` in any interpretation having it. -/
theorem sinAddSq_holds (I : Interp 𝕜)
    (hadd : ∀ a b : 𝕜, I.sin (a + b) = I.sin a * I.cos b + I.cos a * I.sin b) :
    AntiderivRecHolds I "x" rule3.conditions rule3.body rule3.result
      rule3.integrals := by
  intro env _ t _
  refine ⟨fun i hi => Eventually.of_forall fun _ => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [Defined, eval, Toolkit.toInt_two]
  · exact Eventually.of_forall fun _ => by simp [rule3, Defined]
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule3.integrals.map (·.1)) Φ "x" w)
        rule3.result) = fun w => I.sin (env "c") * Φ "I1" w + I.cos (env "c") * Φ "I2" w := by
      funext w
      simp [rule3, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule3, eval, Toolkit.toInt_two, hadd]

theorem rule3_real : rule3.Holds .real := sinAddSq_holds Interp.real Real.sin_add

theorem rule3_complex : rule3.Holds .complex :=
  sinAddSq_holds Interp.complex Complex.sin_add

/-- The addition formula proves `rule4`. -/
theorem cosAddSq_holds (I : Interp 𝕜)
    (hadd : ∀ a b : 𝕜, I.cos (a + b) = I.cos a * I.cos b - I.sin a * I.sin b) :
    AntiderivRecHolds I "x" rule4.conditions rule4.body rule4.result
      rule4.integrals := by
  intro env _ t _
  refine ⟨fun i hi => Eventually.of_forall fun _ => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [Defined, eval, Toolkit.toInt_two]
  · exact Eventually.of_forall fun _ => by simp [rule4, Defined]
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule4.integrals.map (·.1)) Φ "x" w)
        rule4.result) =
        fun w => I.cos (env "c") * Φ "I1" w + -1 * I.sin (env "c") * Φ "I2" w := by
      funext w
      simp [rule4, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp only [rule4, eval, Interp.toInt?_cast, Function.update_self, Function.update_apply]
    simp [hadd]
    ring

theorem rule4_real : rule4.Holds .real := cosAddSq_holds Interp.real Real.cos_add

theorem rule4_complex : rule4.Holds .complex :=
  cosAddSq_holds Interp.complex Complex.cos_add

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- RUBI rule10_nondegenerate: `u = g(x)`. -/
theorem rubi4112r10Nondeg_holds (I : Interp 𝕜) (C : Calc I) :
    AntiderivSubstHolds I "x" rule10_nondegenerate.conditions rule10_nondegenerate.body rule10_nondegenerate.result rule10_nondegenerate.integrals
      rule10_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using Interp.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using Interp.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine antiderivSubst_chain C _ (rule10_nondegenerate.integrals.head!.2) (rule10_nondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc4 := hcs (.eq (.var "n") (.int (-2))) (by simp [rule10_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc4
  have hc5 := hcs (.ne (.var "f") (.int 0)) (by simp [rule10_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc5
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, hkp] at h0
  have hkpp1 : I.toInt? (env "p" + 1) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : I.toInt? (env "p" + 2) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : I.toInt? (env "p" + -1) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : I.toInt? (env "p" + -2) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rule10_nondegenerate, Defined, eval, hm2, hc4, hkp] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc5]
  · simp [rule10_nondegenerate, eval, Ok, Expr.varList, hm1]
    try tauto
  · simp [rule10_nondegenerate, eval, d, hm1, hm11, hc5]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rule10_nondegenerate, Defined, eval, hm1, hm2, h2, hc4, hkp] at hv ⊢
    try tauto
  · simp [rule10_nondegenerate, eval, d, hm1, hm2, h2, hm11, hc4, hkp]
    try field_simp

theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real := rubi4112r10Nondeg_holds Interp.real Calc.real

theorem rule10_nondegenerate_complex : rule10_nondegenerate.Holds .complex := rubi4112r10Nondeg_holds Interp.complex Calc.complex

/-- RUBI rule9_nondegenerate: `u = g(x)`. -/
theorem rubi4112r9Nondeg_holds (I : Interp 𝕜) (C : Calc I) :
    AntiderivSubstHolds I "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result rule9_nondegenerate.integrals
      rule9_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using Interp.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using Interp.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine antiderivSubst_chain C _ (rule9_nondegenerate.integrals.head!.2) (rule9_nondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc4 := hcs (.eq (.var "n") (.int (-2))) (by simp [rule9_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc4
  have hc5 := hcs (.ne (.var "f") (.int 0)) (by simp [rule9_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc5
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, hkp] at h0
  have hkpp1 : I.toInt? (env "p" + 1) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : I.toInt? (env "p" + 2) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : I.toInt? (env "p" + -1) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : I.toInt? (env "p" + -2) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rule9_nondegenerate, Defined, eval, hm2, hc4, hkp] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc5]
  · simp [rule9_nondegenerate, eval, Ok, Expr.varList, hm1]
    try tauto
  · simp [rule9_nondegenerate, eval, d, hm1, hm11, hc5]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rule9_nondegenerate, Defined, eval, hm1, hm2, h2, hc4, hkp] at hv ⊢
    try tauto
  · simp [rule9_nondegenerate, eval, d, hm1, hm2, h2, hm11, hc4, hkp]
    try field_simp

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := rubi4112r9Nondeg_holds Interp.real Calc.real

theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex := rubi4112r9Nondeg_holds Interp.complex Calc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.12 #17: rewriting as the same integral. -/
theorem rubi4112r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env _ t hF
  simp [rule19, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rubi4112r17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rubi4112r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #18: rewriting as the same integral. -/
theorem rubi4112r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions
      rule20.body rule20.result
      rule20.integrals := by
  intro env _ t hF
  simp [rule20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule20_fractional_real : rule20.HoldsF .real :=
  rubi4112r18_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  rubi4112r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #11: rewriting as another integral. -/
theorem rubi4112r11xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule11_xNondegenerate.conditions
      rule11_xNondegenerate.body rule11_xNondegenerate.result
      rule11_xNondegenerate.integrals rule11_xNondegenerate.substs := by
  intro env hcs t hF
  simp [rule11_xNondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ⟨hn1, hri1⟩, hn2, hn3⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined (a + b * I.sin (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (fc.sin _) (((hasDerivAt_id'
      (P.pow (e + f * t) n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb2.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow (e + f * v) n) h1
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hb1 hb2 h1
  generalize P.pow (a + b * I.sin (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (e + f * t) n = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  field_simp

theorem rule11_xNondegenerate_fractional_real : rule11_xNondegenerate.HoldsF .real :=
  rubi4112r11xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rule11_xNondegenerate_fractional_complex : rule11_xNondegenerate.HoldsF .complex :=
  rubi4112r11xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 4.1.12 #12: rewriting as another integral. -/
theorem rubi4112r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule12_nondegenerate.conditions
      rule12_nondegenerate.body rule12_nondegenerate.result
      rule12_nondegenerate.integrals rule12_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule12_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ⟨hn1, hri1⟩, hn2, hn3⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined (a + b * I.cos (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (fc.cos _) (((hasDerivAt_id'
      (P.pow (e + f * t) n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb2.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow (e + f * v) n) h1
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hb1 hb2 h1
  generalize P.pow (a + b * I.cos (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (e + f * t) n = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * cs1 = z2 at *
  field_simp

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  rubi4112r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex :=
  rubi4112r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule21_fractional_real : rule21.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule22_fractional_real : rule22.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S4_1_12

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_12.rule10_complex : OSR.Rubi.S4_1_12.rule10.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_12.rule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule10, OSR.Rubi.S4_1_12.rule10_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule10_nondegenerate_complex

theorem OSR.Rubi.S4_1_12.rule10_real : OSR.Rubi.S4_1_12.rule10.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_12.rule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule10, OSR.Rubi.S4_1_12.rule10_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule10_nondegenerate_real

theorem OSR.Rubi.S4_1_12.rule11_x_fractional_complex : OSR.Rubi.S4_1_12.rule11_x.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_12.rule11_xNondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule11_x, OSR.Rubi.S4_1_12.rule11_xNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [OSR.Rubi.S4_1_12.rule11_x])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule11_x])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule11_x])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_12.rule11_xNondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_12.rule11_x_fractional_real : OSR.Rubi.S4_1_12.rule11_x.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_12.rule11_xNondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule11_x, OSR.Rubi.S4_1_12.rule11_xNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [OSR.Rubi.S4_1_12.rule11_x])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule11_x])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule11_x])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_12.rule11_xNondegenerate_fractional_real

theorem OSR.Rubi.S4_1_12.rule11_x_real : OSR.Rubi.S4_1_12.rule11_x.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_12.rule11_xNondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule11_x, OSR.Rubi.S4_1_12.rule11_xNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [OSR.Rubi.S4_1_12.rule11_x])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule11_x])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule11_x])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_12.rule11_xNondegenerate_real

theorem OSR.Rubi.S4_1_12.rule12_fractional_complex : OSR.Rubi.S4_1_12.rule12.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_12.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule12, OSR.Rubi.S4_1_12.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [OSR.Rubi.S4_1_12.rule12])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule12])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule12])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_12.rule12_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_12.rule12_fractional_real : OSR.Rubi.S4_1_12.rule12.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_12.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule12, OSR.Rubi.S4_1_12.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [OSR.Rubi.S4_1_12.rule12])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule12])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule12])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_12.rule12_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_12.rule12_real : OSR.Rubi.S4_1_12.rule12.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_12.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.var "n") (.var "f")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule12, OSR.Rubi.S4_1_12.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (by simp [OSR.Rubi.S4_1_12.rule12])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule12])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule12])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_12.rule12_nondegenerate_real

theorem OSR.Rubi.S4_1_12.rule9_complex : OSR.Rubi.S4_1_12.rule9.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_12.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule9, OSR.Rubi.S4_1_12.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule9_nondegenerate_complex

theorem OSR.Rubi.S4_1_12.rule9_real : OSR.Rubi.S4_1_12.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_12.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule9, OSR.Rubi.S4_1_12.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule9_nondegenerate_real
