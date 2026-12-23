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
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_1_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_6

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem sineFactor_holds (C : Calc I) : rule3_constant.HoldsIn I := by
  refine Toolkit.extract C rule3_constant.conditions Toolkit.Statements.linear (Toolkit.Statements.outer .arcsin "n" (Toolkit.Statements.linearParts_affine "c" "d"))
    (Toolkit.Statements.outer .arcsin "n" (.var "c")) (by decide) (by simp [Toolkit.Statements.linear, Toolkit.Statements.linearParts_affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hd := hc (.eq (.var "d") (.int 0)) (by simp [rule3_constant])
  norm_num [Cond.Holds, Defined, eval] at hd
  simp [Toolkit.Statements.outer, Toolkit.Statements.linearParts_affine, Defined, eval, hd]

theorem rule3_constant_real : rule3_constant.Holds .real :=
  sineFactor_holds Calc.real

theorem rule3_constant_complex : rule3_constant.Holds .complex :=
  sineFactor_holds Calc.complex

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

/-- integration.rubi_5_1_6_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r1_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19658
  description := "RUBI 5.1.6 #1"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:1" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#1"

/-- integration.rubi_5_1_6_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r2_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19405
  description := "RUBI 5.1.6 #2"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:2" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#2"

/-- integration.rubi_5_1_6_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r3_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19338
  description := "RUBI 5.1.6 #3"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#3"

/-- integration.rubi_5_1_6_r4 with non-degeneracy conditions (numerically checked) -/
def rule4_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r4_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19085
  description := "RUBI 5.1.6 #4"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#4"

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

/-- RUBI 5.1.6 #1: `x ↦ c + d x`. -/
theorem rubi516r1Nondeg_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule1_nondegenerate.conditions rule1_nondegenerate.body rule1_nondegenerate.result rule1_nondegenerate.integrals
      rule1_nondegenerate.substs :=
  Toolkit.antiderivSubst_affine (I := I) (rule1_nondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Cond.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rule1_nondegenerate]))

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := rubi516r1Nondeg_holds Interp.real

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex := rubi516r1Nondeg_holds Interp.complex

/-- RUBI 5.1.6 #2: `x ↦ c + d x`. -/
theorem rubi516r2Nondeg_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals
      rule2_nondegenerate.substs :=
  Toolkit.antiderivSubst_affine (I := I) (rule2_nondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Cond.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rule2_nondegenerate]))

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := rubi516r2Nondeg_holds Interp.real

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := rubi516r2Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.IntegrationNum1

/-- RUBI rule3_nondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi516r3Nondeg_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.result rule3_nondegenerate.integrals
      rule3_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rule3_nondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Cond.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rule3_nondegenerate])
  exact Toolkit.antiderivSubst_affine_of (I := I) rule3_nondegenerate.body (rule3_nondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rule3_nondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))) := by rfl
      have e2 : Expr.subst [("x", Toolkit.affineSub "c" "d")] (rule3_nondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1))))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))) := by rfl
      rw [e1, e2]
      apply Toolkit.subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := rubi516r3Nondeg_holds Interp.real

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := rubi516r3Nondeg_holds Interp.complex

/-- RUBI rule4_nondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi516r4Nondeg_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) :
    AntiderivSubstHolds I "x" rule4_nondegenerate.conditions rule4_nondegenerate.body rule4_nondegenerate.result rule4_nondegenerate.integrals
      rule4_nondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rule4_nondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Cond.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rule4_nondegenerate])
  exact Toolkit.antiderivSubst_affine_of (I := I) rule4_nondegenerate.body (rule4_nondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rule4_nondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))) := by rfl
      have e2 : Expr.subst [("x", Toolkit.affineSub "c" "d")] (rule4_nondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1))))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))) := by rfl
      rw [e1, e2]
      apply Toolkit.subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := rubi516r4Nondeg_holds Interp.real

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex := rubi516r4Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.6 #1: rewriting as another integral. -/
theorem rubi516r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivSubstHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body rule1_nondegenerate.result
      rule1_nondegenerate.integrals rule1_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hban := ic.arcsin_near (r := fun x => 1 + (-(c + d * x) ^ 2)) hba (Or.inr (by tauto))
    (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c + d * x) ^ 2)) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c + d * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c + d * x) ^ 2)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arcsin x :=
    ic.arcsin_nhds _ hba.self_of_nhds (by convert hbas2u0 using 1; ring)
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arcsin x) n :=
    (((chain (f := fun x => x) (ic.arcsin_at (r := 1 + (-(c + d * t) ^ 2)) hba.self_of_nhds hbas20
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbar2 hbas2 h1
  generalize P.pow (a + b * I.fn Op1.arcsin (c + d * t)) n = W1 at *
  generalize I.root (1 + (-(c + d * t) ^ 2)) 2 = z1 at *
  generalize I.fn Op1.arcsin (c + d * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi516r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi516r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.6 #2: rewriting as another integral. -/
theorem rubi516r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivSubstHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body rule2_nondegenerate.result
      rule2_nondegenerate.integrals rule2_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hban := ic.arcsin_near (r := fun x => 1 + (-(c + d * x) ^ 2))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (Or.inr (by tauto)) (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c + d * x) ^ 2)) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c + d * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c + d * x) ^ 2)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne hbar2.self_of_nhds (K.ne_of_closed_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_of_closed_neg_one hbas2.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arccos x :=
    (ic.arcsin_nhds _ ((ic.arccos_iff _).1 hba.self_of_nhds)
      (by convert hbas2u0 using 1; ring)).mono fun _ h => (ic.arccos_iff _).2 h
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arccos x) n :=
    (((chain (f := fun x => x) (ic.arccos_at (r := 1 + (-(c + d * t) ^ 2)) hba.self_of_nhds hbas20
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbar2 hbas2 h1
  generalize P.pow (a + b * I.fn Op1.arccos (c + d * t)) n = W1 at *
  generalize I.root (1 + (-(c + d * t) ^ 2)) 2 = z1 at *
  generalize I.fn Op1.arccos (c + d * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi516r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi516r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.6 #3: rewriting as another integral. -/
theorem rubi516r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivSubstHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body rule3_nondegenerate.result
      rule3_nondegenerate.integrals rule3_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbbn := ic.arcsin_near (r := fun x => 1 + (-(c + d * x) ^ 2)) hbb (Or.inr (by tauto))
    (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c + d * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c + d * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c + d * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arcsin x :=
    ic.arcsin_nhds _ hbb.self_of_nhds (by convert hbbs3u0 using 1; ring)
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arcsin x) n :=
    (((chain (f := fun x => x) (ic.arcsin_at (r := 1 + (-(c + d * t) ^ 2)) hbb.self_of_nhds hbbs30
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn Op1.arcsin (c + d * t)) n = W1 at *
  generalize I.root (1 + (-(c + d * t) ^ 2)) 2 = z1 at *
  generalize I.fn Op1.arcsin (c + d * t) = z2 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  field_simp

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi516r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  rubi516r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.6 #4: rewriting as another integral. -/
theorem rubi516r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivSubstHoldsF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body rule4_nondegenerate.result
      rule4_nondegenerate.integrals rule4_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule4_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbbn := ic.arcsin_near (r := fun x => 1 + (-(c + d * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (Or.inr (by tauto)) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c + d * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c + d * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c + d * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arccos x :=
    (ic.arcsin_nhds _ ((ic.arccos_iff _).1 hbb.self_of_nhds)
      (by convert hbbs3u0 using 1; ring)).mono fun _ h => (ic.arccos_iff _).2 h
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arccos x) n :=
    (((chain (f := fun x => x) (ic.arccos_at (r := 1 + (-(c + d * t) ^ 2)) hbb.self_of_nhds hbbs30
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn Op1.arccos (c + d * t)) n = W1 at *
  generalize I.root (1 + (-(c + d * t) ^ 2)) 2 = z1 at *
  generalize I.fn Op1.arccos (c + d * t) = z2 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  field_simp

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  rubi516r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  rubi516r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.6 #3: rewriting as another integral. -/
theorem sineFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule3_constant.conditions
      rule3_constant.body rule3_constant.result
      rule3_constant.integrals := by
  intro env hcs t hF
  simp [rule3_constant, Toolkit.Statements.outer, Toolkit.Statements.linear, Toolkit.Statements.linearParts_affine,
    CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn Op1.arcsin c) n = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn Op1.arcsin c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rule3_constant_fractional_real : rule3_constant.HoldsF .real :=
  sineFactor_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule3_constant_fractional_complex : rule3_constant.HoldsF .complex :=
  sineFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule5_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule5.x rule5.conditions rule5.body rule5.result
      rule5.integrals rule5.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalF, show rule5.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule5_fractional_real : CRule.HoldsF rule5 .real :=
  rule5_substF PowerCalc.real PowerAlg.real

theorem rule5_fractional_complex : CRule.HoldsF rule5 .complex :=
  rule5_substF PowerCalc.complex PowerAlg.complex

theorem rule6_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule6.x rule6.conditions rule6.body rule6.result
      rule6.integrals rule6.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalF, show rule6.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule6_fractional_real : CRule.HoldsF rule6 .real :=
  rule6_substF PowerCalc.real PowerAlg.real

theorem rule6_fractional_complex : CRule.HoldsF rule6 .complex :=
  rule6_substF PowerCalc.complex PowerAlg.complex

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow
    (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalF, show rule7.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule7_fractional_real : CRule.HoldsF rule7 .real :=
  rule7_substF PowerCalc.real PowerAlg.real

theorem rule7_fractional_complex : CRule.HoldsF rule7 .complex :=
  rule7_substF PowerCalc.complex PowerAlg.complex

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow
    (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalF, show rule8.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule8_fractional_real : CRule.HoldsF rule8 .real :=
  rule8_substF PowerCalc.real PowerAlg.real

theorem rule8_fractional_complex : CRule.HoldsF rule8 .complex :=
  rule8_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions (away rule12.body rule12.excluded) rule12.result
        rule12.integrals := by
  refine L.reduction_near (derivative% rule12) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule12, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b
      * I.fn .arcsin (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * ((a + b
      * I.fn .arcsin (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * ((a + b * I.fn .arcsin (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := arcsin_sq ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ H5)), H5, hp1.1⟩, mul_ne_zero (H3)
      (H4)⟩, fun _ => FnDeriv.arcsin ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FnDeriv.arcsin ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_relation ((2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b * n * (a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + I.fn .arcsin (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arcsin (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H5)))
  refine eq_of_relation ((2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arcsin (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_relation (((-1) * 2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arcsin (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H5)) hn7)
  have hx2 : a + b * I.fn .arcsin (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arcsin (c + d * x ^ 2) * b = a + b * I.fn .arcsin (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arcsin (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule12_v2fractional_real :
    CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule12_reduction (Laws.realWith E) (InvCalc.realWith E)⟩⟩

theorem rule12_v2fractional_complex :
    CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule12_reduction (Laws.complexWith E) (InvCalc.complexWith E)⟩⟩

theorem rule12_listRule12_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule12_listRule12.conditions (away rule12_listRule12.body
        rule12_listRule12.excluded) rule12_listRule12.result rule12_listRule12.integrals := by
  refine L.reduction_near (derivative% rule12_listRule12) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule12_listRule12, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, zero_div, add_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b
      * I.fn .arcsin (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * ((a + b
      * I.fn .arcsin (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * ((a + b * I.fn .arcsin (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := arcsin_sq ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ H5)), H5, hp1.1⟩, mul_ne_zero (H3)
      (H4)⟩, fun _ => FnDeriv.arcsin ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FnDeriv.arcsin ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_relation ((2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b * n * (a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + I.fn .arcsin (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arcsin (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H5)))
  refine eq_of_relation ((2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arcsin (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_relation (((-1) * 2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arcsin (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H5)) hn7)
  have hx2 : a + b * I.fn .arcsin (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arcsin (c + d * x ^ 2) * b = a + b * I.fn .arcsin (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arcsin (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule12_listRule12_v2fractional_real :
    CRule.HoldsFX rule12_listRule12.heads rule12_listRule12 .real :=
  ⟨by simp [Supported, rule12_listRule12.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule12_listRule12_reduction (Laws.realWith E) (InvCalc.realWith E)⟩⟩

theorem rule12_listRule12_v2fractional_complex :
    CRule.HoldsFX rule12_listRule12.heads rule12_listRule12 .complex :=
  ⟨by simp [Supported, rule12_listRule12.heads], fun E _ =>
    ⟨excludedIsolated_x _ _,
        rule12_listRule12_reduction (Laws.complexWith E) (InvCalc.complexWith E)⟩⟩

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions (away rule13.body rule13.excluded) rule13.result
        rule13.integrals := by
  refine L.reduction_near (derivative% rule13) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule13, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b
      * I.fn .arccos (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b
      * I.fn .arccos (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b * I.fn .arccos (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := arccos_sq ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))), H5, hp1.1⟩,
      mul_ne_zero (H3) (H4)⟩, fun _ => FnDeriv.arccos ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FnDeriv.arccos ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_relation ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b * n * (-(a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2) - I.fn .arccos (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arccos (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H5))))
  refine eq_of_relation (((-1) * 2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_relation ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))) hn7)
  have hx2 : a + b * I.fn .arccos (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arccos (c + d * x ^ 2) * b = a + b * I.fn .arccos (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccos (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule13_v2fractional_real :
    CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule13_reduction (Laws.realWith E) (InvCalc.realWith E)⟩⟩

theorem rule13_v2fractional_complex :
    CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule13_reduction (Laws.complexWith E) (InvCalc.complexWith E)⟩⟩

theorem rule13_listRule13_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule13_listRule13.conditions (away rule13_listRule13.body
        rule13_listRule13.excluded) rule13_listRule13.result rule13_listRule13.integrals := by
  refine L.reduction_near (derivative% rule13_listRule13) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule13_listRule13, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, zero_div, add_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b
      * I.fn .arccos (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b
      * I.fn .arccos (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b * I.fn .arccos (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := arccos_sq ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))), H5, hp1.1⟩,
      mul_ne_zero (H3) (H4)⟩, fun _ => FnDeriv.arccos ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FnDeriv.arccos ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_relation ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b * n * (-(a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2) - I.fn .arccos (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arccos (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H5))))
  refine eq_of_relation (((-1) * 2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_relation ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))) hn7)
  have hx2 : a + b * I.fn .arccos (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arccos (c + d * x ^ 2) * b = a + b * I.fn .arccos (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccos (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule13_listRule13_v2fractional_real :
    CRule.HoldsFX rule13_listRule13.heads rule13_listRule13 .real :=
  ⟨by simp [Supported, rule13_listRule13.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule13_listRule13_reduction (Laws.realWith E) (InvCalc.realWith E)⟩⟩

theorem rule13_listRule13_v2fractional_complex :
    CRule.HoldsFX rule13_listRule13.heads rule13_listRule13 .complex :=
  ⟨by simp [Supported, rule13_listRule13.heads], fun E _ =>
    ⟨excludedIsolated_x _ _,
        rule13_listRule13_reduction (Laws.complexWith E) (InvCalc.complexWith E)⟩⟩

end

end OSR.Rubi.S5_1_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S5_1_6.rule1_complex : OSR.Rubi.S5_1_6.rule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S5_1_6.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule1, OSR.Rubi.S5_1_6.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule1_nondegenerate_complex

theorem OSR.Rubi.S5_1_6.rule1_fractional_complex : OSR.Rubi.S5_1_6.rule1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S5_1_6.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule1, OSR.Rubi.S5_1_6.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule1_nondegenerate_fractional_complex

theorem OSR.Rubi.S5_1_6.rule1_fractional_real : OSR.Rubi.S5_1_6.rule1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_1_6.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule1, OSR.Rubi.S5_1_6.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule1_nondegenerate_fractional_real

theorem OSR.Rubi.S5_1_6.rule1_real : OSR.Rubi.S5_1_6.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_6.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule1, OSR.Rubi.S5_1_6.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule1_nondegenerate_real

theorem OSR.Rubi.S5_1_6.rule2_complex : OSR.Rubi.S5_1_6.rule2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S5_1_6.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule2, OSR.Rubi.S5_1_6.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule2_nondegenerate_complex

theorem OSR.Rubi.S5_1_6.rule2_fractional_complex : OSR.Rubi.S5_1_6.rule2.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S5_1_6.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule2, OSR.Rubi.S5_1_6.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule2_nondegenerate_fractional_complex

theorem OSR.Rubi.S5_1_6.rule2_fractional_real : OSR.Rubi.S5_1_6.rule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_1_6.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule2, OSR.Rubi.S5_1_6.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S5_1_6.rule2_real : OSR.Rubi.S5_1_6.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_6.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule2, OSR.Rubi.S5_1_6.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule2_nondegenerate_real

theorem OSR.Rubi.S5_1_6.rule3_complex : OSR.Rubi.S5_1_6.rule3.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S5_1_6.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule3, OSR.Rubi.S5_1_6.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule3_nondegenerate_complex

theorem OSR.Rubi.S5_1_6.rule3_fractional_complex : OSR.Rubi.S5_1_6.rule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S5_1_6.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule3, OSR.Rubi.S5_1_6.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S5_1_6.rule3_fractional_real : OSR.Rubi.S5_1_6.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_1_6.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule3, OSR.Rubi.S5_1_6.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S5_1_6.rule3_real : OSR.Rubi.S5_1_6.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_6.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule3, OSR.Rubi.S5_1_6.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule3_nondegenerate_real

theorem OSR.Rubi.S5_1_6.rule4_complex : OSR.Rubi.S5_1_6.rule4.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S5_1_6.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule4, OSR.Rubi.S5_1_6.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule4_nondegenerate_complex

theorem OSR.Rubi.S5_1_6.rule4_fractional_complex : OSR.Rubi.S5_1_6.rule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S5_1_6.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule4, OSR.Rubi.S5_1_6.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S5_1_6.rule4_fractional_real : OSR.Rubi.S5_1_6.rule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_1_6.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule4, OSR.Rubi.S5_1_6.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule4_nondegenerate_fractional_real

theorem OSR.Rubi.S5_1_6.rule4_real : OSR.Rubi.S5_1_6.rule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_6.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_6.rule4, OSR.Rubi.S5_1_6.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_6.rule4_nondegenerate_real
