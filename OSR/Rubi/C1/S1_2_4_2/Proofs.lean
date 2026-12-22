module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_4_2.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.AffineSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_4_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem monoImproperTrinomEq_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  intro env hc t hF
  have hq : env "q" = env "n" := by
    have h := (hc (.eq (.var "q") (.var "n")) (by simp [rule1])).2.2
    simp only [eval] at h
    exact h
  have hr : env "r" = env "n" := by
    have h := (hc (.eq (.var "r") (.var "n")) (by simp [rule1])).2.2
    simpa only [eval] using h
  have hsum : ∀ w : 𝕜, ∀ k : ℤ, env "a" * w ^ k + env "b" * w ^ k + env "c" * w ^ k =
      (env "a" + env "b" + env "c") * w ^ k := fun w k => by ring
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1, Defined, eval, hq, hr, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1, Defined, eval, hq, hr, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1, Defined, eval, hq, hr, hkp] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule1, Defined, eval, hq, hr, hkm, hkn, hkp, hsum] at hw ⊢
    exact hw
  · exact Eventually.of_forall fun _ => by simp [rule1, Defined]
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule1.integrals.map (·.1)) Φ "x" w)
        rule1.result) = Φ "I1" := by
      funext w
      simp [rule1, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule1, eval, hq, hr, hkm, hkn, hkp, hsum]

theorem rule1_real : rule1.Holds .real := monoImproperTrinomEq_holds Interp.real

theorem rule1_complex : rule1.Holds .complex := monoImproperTrinomEq_holds Interp.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule21_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule21.x rule21.conditions rule21.body rule21.result
      rule21.integrals rule21.substs :=
  antiderivSubstHoldsF_affine K "u0" "u1" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow .linear_self (.var rfl) (by decide)) (.pow (.app2 _ (.app2 _
    (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by decide))) (.app2 _ (.var rfl) (.pow
    .linear_self (.var rfl) (by decide)))) (.app2 _ (.var rfl) (.pow .linear_self (.of_eq (hc _
    (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedF]) (by simp [evalF, show
    rule21.x = "x" from rfl])) (by decide)))) (.var rfl) (by decide))

theorem rule21_fractional_real : CRule.HoldsF rule21 .real :=
  rule21_substF PowerCalc.real PowerAlg.real

theorem rule21_fractional_complex : CRule.HoldsF rule21 .complex :=
  rule21_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_4_2
