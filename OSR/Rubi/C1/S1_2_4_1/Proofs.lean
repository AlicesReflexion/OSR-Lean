module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_4_1.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.AffineSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_4_1

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem improperTrinomEq_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule1.conditions listRule1.body listRule1.result listRule1.integrals := by
  intro env hc t hF
  have hq : env "q" = env "n" := by
    have h := (hc (.eq (.var "n") (.var "q")) (by simp [listRule1])).2.2
    simp only [eval] at h
    exact h.symm
  have hr : env "r" = env "n" := by
    have h := (hc (.eq (.var "r") (.var "n")) (by simp [listRule1])).2.2
    simpa only [eval] using h
  have hsum : ∀ w : 𝕜, ∀ k : ℤ, env "a" * w ^ k + env "b" * w ^ k + env "c" * w ^ k =
      (env "a" + env "b" + env "c") * w ^ k := fun w k => by ring
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1, Defined, eval, hq, hr, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1, Defined, eval, hq, hr, hkp] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [listRule1, Defined, eval, hq, hr, hkn, hkp, hsum] at hw ⊢
    exact hw
  · exact Eventually.of_forall fun _ => by simp [listRule1, Defined]
  · simp only [listRule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule1.integrals.map (·.1)) Φ "x" w)
        listRule1.result) = Φ "I1" := by
      funext w
      simp [listRule1, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule1, eval, hq, hr, hkn, hkp, hsum]

theorem listRule1_real : listRule1.Holds .real := improperTrinomEq_holds Interp.real

theorem listRule1_complex : listRule1.Holds .complex := improperTrinomEq_holds Interp.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule10_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule10.x rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs :=
  antiderivSubstHoldsF_affine K "u0" "u1" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .pow (.app2 _ (.app2 _ (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by
    decide))) (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by decide)))) (.app2 _ (.var rfl)
    (.pow .linear_self (.of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp
    [DefinedF]) (by simp [evalF, show rule10.x = "x" from rfl])) (by decide)))) (.var rfl) (by
    decide)

theorem rule10_fractional_real : CRule.HoldsF rule10 .real :=
  rule10_substF PowerCalc.real PowerAlg.real

theorem rule10_fractional_complex : CRule.HoldsF rule10 .complex :=
  rule10_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_4_1
