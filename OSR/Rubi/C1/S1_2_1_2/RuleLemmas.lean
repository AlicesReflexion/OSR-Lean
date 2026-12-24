module

public import OSR.Toolkit.General
public import OSR.Toolkit.TrinomialProducts
public import OSR.Rubi.C1.S1_2_1_2.Stated

@[expose] public section
noncomputable section

/-! # Section 1.2.1.2, about the statements of its rules: a quadratic that the conditions of rule 1 make constant, and the proofs of rule 13

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem constantQuadratic (env : String → 𝕜)
    (hc : ∀ c ∈ Rubi.S1_2_1_2.rule1_constant.conditions, c.Holds I env) (t : 𝕜) :
    (Defined I (Function.update env "x" t) Statements.quadratic → Defined I env Statements.constantFactor_scalar) ∧
    eval I (Function.update env "x" t) Statements.quadratic = eval I env Statements.constantFactor_scalar := by
  have h := hc Rubi.S1_2_1_2.rule1_constant.conditions[0]! (by simp [Rubi.S1_2_1_2.rule1_constant])
  have hz := hc (.eq (.var "c") (.int 0)) (by simp [Rubi.S1_2_1_2.rule1_constant])
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [Cond.Holds, Defined, eval] at hz
  norm_num [Rubi.S1_2_1_2.rule1_constant, Cond.Holds, Defined, eval, two, hz] at h
  norm_num [Statements.quadratic, Statements.constantFactor_scalar, Statements.linearParts_affine, Defined, eval, two, hz, h]

end

end OSR.Toolkit

namespace OSR.Rubi.S1_2_1_2

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 600000 in
theorem cubic_holds [CharZero 𝕜] (C : Calc I) (cs : List Cond) (hc : Cond.eq (.var "p") (.int 1) ∈ cs) :
    AntiderivHoldsUnder I "x" cs listRule13_linearTimesTrinomialPowerCubic.body Toolkit.Statements.cubicPrimitive := by
  refine antideriv_open C _ _ ?_
  intro env hcs t _
  have ep := hcs _ hc
  norm_num [Cond.Holds, Defined, eval] at ep
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [listRule13_linearTimesTrinomialPowerCubic, Toolkit.Statements.cubicPrimitive, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, Ok, d, Defined, eval, Expr.varList, ep, one, two]
  ring

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 900000 in
theorem raiseQuadratic (C : Calc I) (cs : List Cond)
    (hc : Cond.ne (.var "p") (.int (-1)) ∈ cs) (hd : Cond.ne Toolkit.Statements.disc (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs listRule13_linearTimesTrinomialPowerHermite.body listRule13_linearTimesTrinomialPowerHermite.result listRule13_linearTimesTrinomialPowerHermite.integrals := by
  refine antiderivRec_open C _ Toolkit.Statements.leading Toolkit.Statements.raisedQ Toolkit.Statements.quadraticHermite_coeff (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hg := hcs _ hd
  have hne := hcs _ hc
  norm_num [Toolkit.Statements.disc, Cond.Holds, Defined, eval] at hg hne
  have h1 : env "p" + 1 ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
  have h0 := hF.self_of_nhds
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [listRule13_linearTimesTrinomialPowerHermite, Toolkit.Statements.quadratic, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [listRule13_linearTimesTrinomialPowerHermite, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, Defined, eval, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [listRule13_linearTimesTrinomialPowerHermite, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, Toolkit.Statements.leading, Toolkit.Statements.quadraticHermite_coeff, Toolkit.Statements.reciprocal, Toolkit.Statements.sTerm, Toolkit.Statements.tTerm,
    Toolkit.Statements.disc, Toolkit.Statements.raisedQ, Toolkit.Statements.increment, Defined, Ok, d, eval, Expr.varList, hp, Toolkit.affineTransfer_readNext hp, Toolkit.toInt_neg_one, two, one, h1, hg]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ p h0]
  generalize (env "a" + env "b" * t + env "c" * t^2)^p = P
  rw [mul_right_comm _ (_⁻¹ * _⁻¹), ← add_mul, ← mul_inv_rev, ← div_eq_mul_inv,
    eq_div_iff (mul_ne_zero h1 hg)]
  ring

end

end OSR.Rubi.S1_2_1_2
