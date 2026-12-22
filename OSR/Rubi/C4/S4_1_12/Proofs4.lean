module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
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
public import OSR.Rubi.C4.S4_1_12.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_12

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology

/-- Linear residual primitives realize the requested slopes at the witness point. -/
theorem badOutput {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (r : CRule) (env : String → K) (t : K)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds I env)
    (source : ∀ᶠ w in 𝓝 t, Defined I (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined I (recEnv env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ AntiderivRecHolds I r.x r.conditions r.body r.result r.integrals := by
  let slope (h : String) := ((r.integrals.lookup h).map (eval I (Function.update env r.x t))).getD 0
  let Φ (h : String) (w : K) := w * slope h
  apply not_antiderivRecHolds_result env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval I (Function.update env r.x t) i.2 := by simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (slope i.1)

def sineEnv {K : Type} [Zero K] [One K] (s : String) : K :=
  if s = "m" ∨ s = "n" then 1 else 0

end

section
open Calculus

def rule95 : CRule := { Toolkit.rubi4112r83 with
  conditions := [(.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.ne (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    recEnv, Real.sin_pi_div_two, Real.sqrt_pos])

end

section
open Calculus

def rule96 : CRule := { Toolkit.rubi4112r84 with
  conditions := [(.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.ne (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    recEnv, Real.sin_pi_div_two, Real.sqrt_pos])

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_12_r75 with non-degeneracy conditions (numerically checked) -/
def rule87_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r75_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:75"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "h") (.var "x")) (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19680
  description := "RUBI 4.1.12 #75"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:75" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#75"

/-- integration.rubi_4_1_12_r76 with non-degeneracy conditions (numerically checked) -/
def rule88_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r76_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:76"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "h") (.var "x")) (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19615
  description := "RUBI 4.1.12 #76"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:76" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#76"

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
open OSR OSR.Calculus OSR.IntegrationNum1

/-- RUBI rule87_nondegenerate: `x ↦ e + f x`, up to identities on 1 subterm. -/
theorem rubi4112r75Nondeg_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule87_nondegenerate.conditions rule87_nondegenerate.body rule87_nondegenerate.result rule87_nondegenerate.integrals
      rule87_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rule87_nondegenerate.conditions, k.Holds I env) → env "f" ≠ 0 :=
    fun env hcs => by simpa [Cond.Holds, Defined, eval] using hcs (.ne (.var "f") (.int 0)) (by simp [rule87_nondegenerate])
  exact Toolkit.antiderivSubst_affine_of (I := I) rule87_nondegenerate.body (rule87_nondegenerate.integrals.head!.2) (c := "e") (d := "f")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0)) (by simp [rule87_nondegenerate])
      simp [Cond.Holds, Defined, eval] at hr0
      have e1 : rule87_nondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", Toolkit.affineSub "e" "f")] (rule87_nondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "f") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply Toolkit.subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (1) * hr0
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rule87_nondegenerate_real : rule87_nondegenerate.Holds .real := rubi4112r75Nondeg_holds Interp.real

theorem rule87_nondegenerate_complex : rule87_nondegenerate.Holds .complex := rubi4112r75Nondeg_holds Interp.complex

/-- RUBI rule88_nondegenerate: `x ↦ e + f x`, up to identities on 1 subterm. -/
theorem rubi4112r76Nondeg_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule88_nondegenerate.conditions rule88_nondegenerate.body rule88_nondegenerate.result rule88_nondegenerate.integrals
      rule88_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rule88_nondegenerate.conditions, k.Holds I env) → env "f" ≠ 0 :=
    fun env hcs => by simpa [Cond.Holds, Defined, eval] using hcs (.ne (.var "f") (.int 0)) (by simp [rule88_nondegenerate])
  exact Toolkit.antiderivSubst_affine_of (I := I) rule88_nondegenerate.body (rule88_nondegenerate.integrals.head!.2) (c := "e") (d := "f")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0)) (by simp [rule88_nondegenerate])
      simp [Cond.Holds, Defined, eval] at hr0
      have e1 : rule88_nondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", Toolkit.affineSub "e" "f")] (rule88_nondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "f") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply Toolkit.subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (1) * hr0
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rule88_nondegenerate_real : rule88_nondegenerate.Holds .real := rubi4112r76Nondeg_holds Interp.real

theorem rule88_nondegenerate_complex : rule88_nondegenerate.Holds .complex := rubi4112r76Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #81 when b n (p + 1) ≠ 0 -/
def rule93_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r81_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:81"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 7160
  description := "RUBI 4.1.12 #81 when b n (p + 1) ≠ 0"
  provenance := Toolkit.Helpers.integrationRec42_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:81" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#81"

/-- RUBI 4.1.12 #82 when b n (p + 1) ≠ 0 -/
def rule94_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r82_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:82"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 7170
  description := "RUBI 4.1.12 #82 when b n (p + 1) ≠ 0"
  provenance := Toolkit.Helpers.integrationRec42_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:82" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#82"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.12 #81** with `b n (p + 1) ≠ 0`. -/
theorem rubi4112r81Nondeg_holds (I : Interp 𝕜) (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) :
    AntiderivHoldsUnder I "x" rule93_nondegenerate.conditions rule93_nondegenerate.body rule93_nondegenerate.result := by
  intro env hc t hF
  have hbn : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule93_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule93_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule93_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule93_nondegenerate, Defined, eval, hkp] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hpq : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn : I.toInt? (env "n") = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hpq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule93_nondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (q < 0 → I.sin (env "a" + env "b" * w ^ (k + 1)) ≠ 0) := by
    intro w h
    simp [rule93_nondegenerate, Defined, eval, hkm, hkp, hkn] at h
    tauto
  have hDG : ∀ w, (k < 0 → w ≠ 0) → (q < 0 → I.sin (env "a" + env "b" * w ^ (k + 1)) ≠ 0) →
      Defined I (Function.update env "x" w) rule93_nondegenerate.result := by
    intro w h1 h2
    simp [rule93_nondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hbn]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule93_nondegenerate.result =
        I.sin (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rule93_nondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule93_nondegenerate.body =
        t ^ k * I.sin (env "a" + env "b" * t ^ (k + 1)) ^ q * I.cos (env "a" + env "b" * t ^ (k + 1)) := by
      simp [rule93_nondegenerate, eval, hkm, hkp, hkn]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule93_nondegenerate.result) =
        fun w => I.sin (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hu : I.sin (env "a" + env "b" * t ^ (k + 1)) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ (k + 1))
        (env "b" * (((k + 1 : ℤ) : 𝕜) * t ^ (k + 1 - 1))) t :=
      ((hasDerivAt_zpow (k + 1) t hx).const_mul (env "b")).const_add (env "a")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu)
      (HasDerivAt.comp t (hs _) hin))).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hn : env "n" = (k : 𝕜) + 1 := by
      rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]
    rw [hn, hpq] at hbn ⊢
    generalize t ^ k = X
    generalize I.sin (env "a" + env "b" * t ^ (k + 1)) ^ q = V
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbn]
    ring

theorem rule93_nondegenerate_real : rule93_nondegenerate.Holds .real :=
  rubi4112r81Nondeg_holds Interp.real Real.hasDerivAt_sin

theorem rule93_nondegenerate_complex : rule93_nondegenerate.Holds .complex :=
  rubi4112r81Nondeg_holds Interp.complex Complex.hasDerivAt_sin

/-- **4.1.12 #82** with `b n (p + 1) ≠ 0`. -/
theorem rubi4112r82Nondeg_holds (I : Interp 𝕜) (hcd : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivHoldsUnder I "x" rule94_nondegenerate.conditions rule94_nondegenerate.body rule94_nondegenerate.result := by
  intro env hc t hF
  have hbn : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule94_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule94_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule94_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule94_nondegenerate, Defined, eval, hkp] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hpq : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn : I.toInt? (env "n") = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hpq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule94_nondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (q < 0 → I.cos (env "a" + env "b" * w ^ (k + 1)) ≠ 0) := by
    intro w h
    simp [rule94_nondegenerate, Defined, eval, hkm, hkp, hkn] at h
    tauto
  have hDG : ∀ w, (k < 0 → w ≠ 0) → (q < 0 → I.cos (env "a" + env "b" * w ^ (k + 1)) ≠ 0) →
      Defined I (Function.update env "x" w) rule94_nondegenerate.result := by
    intro w h1 h2
    simp [rule94_nondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hbn]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule94_nondegenerate.result =
        -1 * I.cos (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rule94_nondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule94_nondegenerate.body =
        t ^ k * I.cos (env "a" + env "b" * t ^ (k + 1)) ^ q * I.sin (env "a" + env "b" * t ^ (k + 1)) := by
      simp [rule94_nondegenerate, eval, hkm, hkp, hkn]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule94_nondegenerate.result) =
        fun w => -1 * I.cos (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hu : I.cos (env "a" + env "b" * t ^ (k + 1)) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ (k + 1))
        (env "b" * (((k + 1 : ℤ) : 𝕜) * t ^ (k + 1 - 1))) t :=
      ((hasDerivAt_zpow (k + 1) t hx).const_mul (env "b")).const_add (env "a")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu)
      (HasDerivAt.comp t (hcd _) hin)).const_mul (-1)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hn : env "n" = (k : 𝕜) + 1 := by
      rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]
    rw [hn, hpq] at hbn ⊢
    generalize t ^ k = X
    generalize I.cos (env "a" + env "b" * t ^ (k + 1)) ^ q = V
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbn]
    ring

theorem rule94_nondegenerate_real : rule94_nondegenerate.Holds .real :=
  rubi4112r82Nondeg_holds Interp.real Real.hasDerivAt_cos

theorem rule94_nondegenerate_complex : rule94_nondegenerate.Holds .complex :=
  rubi4112r82Nondeg_holds Interp.complex Complex.hasDerivAt_cos

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.12 #69: rewriting as the same integral. -/
theorem rubi4112r69_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule77.conditions
      rule77.body rule77.result
      rule77.integrals := by
  intro env _ t hF
  simp [rule77, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule77_fractional_real : rule77.HoldsF .real :=
  rubi4112r69_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule77_fractional_complex : rule77.HoldsF .complex :=
  rubi4112r69_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #70: rewriting as the same integral. -/
theorem rubi4112r70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule78.conditions
      rule78.body rule78.result
      rule78.integrals := by
  intro env _ t hF
  simp [rule78, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule78_fractional_real : rule78.HoldsF .real :=
  rubi4112r70_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule78_fractional_complex : rule78.HoldsF .complex :=
  rubi4112r70_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #77: rewriting as the same integral. -/
theorem rubi4112r77_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule89.conditions
      rule89.body rule89.result
      rule89.integrals := by
  intro env _ t hF
  simp [rule89, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule89_fractional_real : rule89.HoldsF .real :=
  rubi4112r77_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule89_fractional_complex : rule89.HoldsF .complex :=
  rubi4112r77_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #78: rewriting as the same integral. -/
theorem rubi4112r78_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule90.conditions
      rule90.body rule90.result
      rule90.integrals := by
  intro env _ t hF
  simp [rule90, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule90_fractional_real : rule90.HoldsF .real :=
  rubi4112r78_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule90_fractional_complex : rule90.HoldsF .complex :=
  rubi4112r78_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.12 #81: closed form. -/
theorem rubi4112r81Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule93_nondegenerate.conditions
      rule93_nondegenerate.body rule93_nondegenerate.result := by
  intro env hcs t hF
  simp [rule93_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + 1) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hp1 hp2
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (n + (-1)) = W3 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rule93_nondegenerate_fractional_real : rule93_nondegenerate.HoldsF .real :=
  rubi4112r81Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule93_nondegenerate_fractional_complex : rule93_nondegenerate.HoldsF .complex :=
  rubi4112r81Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #82: closed form. -/
theorem rubi4112r82Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule94_nondegenerate.conditions
      rule94_nondegenerate.body rule94_nondegenerate.result := by
  intro env hcs t hF
  simp [rule94_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_neg).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + 1) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hp1 hp2
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (n + (-1)) = W3 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rule94_nondegenerate_fractional_real : rule94_nondegenerate.HoldsF .real :=
  rubi4112r82Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule94_nondegenerate_fractional_complex : rule94_nondegenerate.HoldsF .complex :=
  rubi4112r82Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.12 #75: rewriting as another integral. -/
theorem rubi4112r75Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule87_nondegenerate.conditions
      rule87_nondegenerate.body rule87_nondegenerate.result
      rule87_nondegenerate.integrals rule87_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule87_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (h * x * f⁻¹) m :=
    (((hasDerivAt_id' (e + f * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (h * (e + f * t) * f⁻¹) m
      have hw := hb1.self_of_nhds
      rw [show g + h * t = h * (e + f * t) * f⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined x n :=
    K.defined_nhds _ _ hb2.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (a + b * I.sin (c + d * P.pow x n)) p :=
    (((chain (f := fun x => c + d * P.pow x n) (fc.sin _)
      (((K.hasDerivAt_comp' (f := fun x => x) hb2.self_of_nhds
      (hasDerivAt_id' (e + f * t))).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => e + f * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : h * (e + f * t) * f⁻¹ = g + h * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  generalize P.pow (a + b * I.sin (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (g + h * t) m = W2 at *
  generalize P.pow (e + f * t) n = W3 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * sn1 = z3 at *
  field_simp

theorem rule87_nondegenerate_fractional_real : rule87_nondegenerate.HoldsF .real :=
  rubi4112r75Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule87_nondegenerate_fractional_complex : rule87_nondegenerate.HoldsF .complex :=
  rubi4112r75Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 4.1.12 #76: rewriting as another integral. -/
theorem rubi4112r76Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule88_nondegenerate.conditions
      rule88_nondegenerate.body rule88_nondegenerate.result
      rule88_nondegenerate.integrals rule88_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule88_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (h * x * f⁻¹) m :=
    (((hasDerivAt_id' (e + f * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (h * (e + f * t) * f⁻¹) m
      have hw := hb1.self_of_nhds
      rw [show g + h * t = h * (e + f * t) * f⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined x n :=
    K.defined_nhds _ _ hb2.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (a + b * I.cos (c + d * P.pow x n)) p :=
    (((chain (f := fun x => c + d * P.pow x n) (fc.cos _)
      (((K.hasDerivAt_comp' (f := fun x => x) hb2.self_of_nhds
      (hasDerivAt_id' (e + f * t))).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => e + f * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : h * (e + f * t) * f⁻¹ = g + h * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  generalize P.pow (a + b * I.cos (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (g + h * t) m = W2 at *
  generalize P.pow (e + f * t) n = W3 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * cs1 = z3 at *
  field_simp

theorem rule88_nondegenerate_fractional_real : rule88_nondegenerate.HoldsF .real :=
  rubi4112r76Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule88_nondegenerate_fractional_complex : rule88_nondegenerate.HoldsF .complex :=
  rubi4112r76Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule91_fractional_real : rule91.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule91_fractional_complex : rule91.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule92_fractional_real : rule92.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule92_fractional_complex : rule92.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S4_1_12

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_12.rule87_complex : OSR.Rubi.S4_1_12.rule87.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_12.rule87_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule87, OSR.Rubi.S4_1_12.rule87_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule87_nondegenerate_complex

theorem OSR.Rubi.S4_1_12.rule87_fractional_complex : OSR.Rubi.S4_1_12.rule87.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_12.rule87_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule87, OSR.Rubi.S4_1_12.rule87_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule87_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_12.rule87_fractional_real : OSR.Rubi.S4_1_12.rule87.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_12.rule87_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule87, OSR.Rubi.S4_1_12.rule87_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule87_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_12.rule87_real : OSR.Rubi.S4_1_12.rule87.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_12.rule87_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule87, OSR.Rubi.S4_1_12.rule87_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule87_nondegenerate_real

theorem OSR.Rubi.S4_1_12.rule88_complex : OSR.Rubi.S4_1_12.rule88.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_12.rule88_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule88, OSR.Rubi.S4_1_12.rule88_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule88_nondegenerate_complex

theorem OSR.Rubi.S4_1_12.rule88_fractional_complex : OSR.Rubi.S4_1_12.rule88.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_12.rule88_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule88, OSR.Rubi.S4_1_12.rule88_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule88_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_12.rule88_fractional_real : OSR.Rubi.S4_1_12.rule88.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_12.rule88_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule88, OSR.Rubi.S4_1_12.rule88_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule88_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_12.rule88_real : OSR.Rubi.S4_1_12.rule88.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_12.rule88_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_12.rule88, OSR.Rubi.S4_1_12.rule88_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_12.rule88_nondegenerate_real

theorem OSR.Rubi.S4_1_12.rule93_complex : OSR.Rubi.S4_1_12.rule93.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_12.rule93_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule93, OSR.Rubi.S4_1_12.rule93_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_12.rule93_nondegenerate_complex

theorem OSR.Rubi.S4_1_12.rule93_fractional_complex : OSR.Rubi.S4_1_12.rule93.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_12.rule93_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule93, OSR.Rubi.S4_1_12.rule93_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_12.rule93_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_12.rule93_fractional_real : OSR.Rubi.S4_1_12.rule93.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_12.rule93_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule93, OSR.Rubi.S4_1_12.rule93_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_12.rule93_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_12.rule93_real : OSR.Rubi.S4_1_12.rule93.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_12.rule93_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule93, OSR.Rubi.S4_1_12.rule93_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule93])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_12.rule93_nondegenerate_real

theorem OSR.Rubi.S4_1_12.rule94_complex : OSR.Rubi.S4_1_12.rule94.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_12.rule94_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule94, OSR.Rubi.S4_1_12.rule94_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_12.rule94_nondegenerate_complex

theorem OSR.Rubi.S4_1_12.rule94_fractional_complex : OSR.Rubi.S4_1_12.rule94.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_12.rule94_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule94, OSR.Rubi.S4_1_12.rule94_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_12.rule94_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_12.rule94_fractional_real : OSR.Rubi.S4_1_12.rule94.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_12.rule94_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule94, OSR.Rubi.S4_1_12.rule94_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_12.rule94_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_12.rule94_real : OSR.Rubi.S4_1_12.rule94.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_12.rule94_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_12.rule94, OSR.Rubi.S4_1_12.rule94_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_1_12.rule94])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_12.rule94_nondegenerate_real
