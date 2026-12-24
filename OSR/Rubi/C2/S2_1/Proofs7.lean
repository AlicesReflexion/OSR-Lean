module

public import OSR.Rubi.C2.S2_1.Stated
public import OSR.Rubi.C2.S2_1.Stated4
public import OSR.Rubi.C2.S2_1.Stated5
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: a square root as substitution, and a power of a power -/

namespace OSR.Rubi.S2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {F' : Expr}

/-- RUBI 2.1 #5 -/
theorem rule6_holdsF (K : PowerCalc I P) (Q : RootCalc I) :
    AntiderivSubstHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals rule6.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule6, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  have hR : ∀ v, I.rootDefined (c + d * v) 2 → (¬I.root (c + d * v) 2 = 0 ∨
      P.powDefined (I.root (c + d * v) 2) (-1)) → I.root (c + d * v) 2 ≠ 0 ∧ c + d * v ≠ 0 ∧
        g * (e + -(c * f * d⁻¹)) + f * g * I.root (c + d * v) 2 ^ 2 * d⁻¹ = g * (e + f * v) :=
      fun v h1 h2 => by
    have h3 : I.root (c + d * v) 2 ≠ 0 := h2.elim id (K.ne_zero _ _)
    have h4 := Q.sq _ h1
    refine ⟨h3, h4 ▸ pow_ne_zero 2 h3, ?_⟩
    rw [h4]
    field_simp
    ring
  have h0 := hF.self_of_nhds
  obtain ⟨h1, -, h2⟩ := hR t h0.2.1 h0.2.2
  have hd2 : d * 2⁻¹ * (I.root (c + d * t) 2)⁻¹ ≠ 0 := by simp [hcs, h1]
  refine ⟨fun _ => 2 * d⁻¹, _, _, strict_root Q (hF.mono fun v h => ⟨h.2.1, (hR v h.2.1 h.2.2).2.1⟩)
    (hasStrictDerivAt_affine c d t) hcs, hd2, hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · rw [h2]
    field_simp
  · simp [hcs, h.2.1, (hR v h.2.1 h.2.2).2.2, h.1]

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_holdsF PowerCalc.real (RootCalc.real .none)

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rule6_holdsF PowerCalc.complex (RootCalc.complex .none)

/-- RUBI 2.1 #14, where the power of `d + e x` in the result has a value. -/
theorem listRule14_offCut (K : PowerCalc I P) (A : PowerAlg I P) {cs : List Cond}
    (O : OffCuts I P listRule14.body F' [])
    (hU : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ v, DefinedF I P (Function.update env "x" v) F' →
      P.powDefined (env "d" + env "e" * v) (env "k" * env "m")) :
    AntiderivRecHoldsF I P "x" cs F' listRule14.result listRule14.integrals := by
  refine antiderivRecHoldsF_at (by decide) fun env hcs t hF => ?_
  replace hU := hF.mono (hU env hcs)
  rw [O.val]
  replace hF := O.eventually hF
  simp [listRule14, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
  have h0 := hF.self_of_nhds
  have hR := hU.self_of_nhds
  refine ⟨_, deriv_pow_pow K A h0.1.1 h0.1.2 hR, ?_, ?_⟩
  · have := A.ne_zero _ _ hR
    generalize P.pow (env "d" + env "e" * t) (env "k" * env "m") = R at *
    field_simp
  · filter_upwards [hF, hU] with v h h1
    have h2 := A.ne_zero _ _ h1
    simp [h, h1, h2]

theorem listRule14_nondegenerate_v2fractional_real :
    listRule14_nondegenerate.HoldsFX listRule14_nondegenerate.heads .real :=
  ⟨by simp [Supported, listRule14_nondegenerate.heads], fun E _ =>
    listRule14_offCut (PowerCalc.realWith E) (PowerAlg.realWith E) (.real E (by simp)) fun env hcs v h => by
      have K := PowerCalc.realWith E
      simp [listRule14_nondegenerate, CondF, evalF, DefinedF, K.pow_neg_one] at hcs
      simp [listRule14_nondegenerate, listRule14, DefinedF, evalF] at h
      exact pow_mul_defined_real h.1.1 h.1.2 hcs.2.2.2⟩

theorem listRule14_v2fractional_complex : listRule14.HoldsFX listRule14.heads .complex :=
  ⟨by simp [Supported, listRule14.heads], fun E _ => ⟨cutThin_of_moves (by decide), by
    have O := OffCuts.complex E listRule14.body listRule14.offCutComplex
    refine listRule14_offCut (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      ⟨O.val, fun env h => ⟨(O.dom env h).1, by simp⟩⟩ fun env _ v h => ?_
    have := (O.dom _ h).2 (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (by simp [listRule14])
    simpa [evalF] using (this.1.2 _).1⟩⟩

end OSR.Rubi.S2_1
