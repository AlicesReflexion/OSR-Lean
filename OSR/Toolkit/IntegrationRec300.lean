module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rewrite
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The affine substitution `c + d x`. -/
def affineSub (c d : String) : Expr := .app2 .add (.var c) (.app2 .mul (.var d) (.var "x"))

theorem eval_affineSub (I : Interp 𝕜) (env : String → 𝕜) {c d : String} (hc : c ≠ "x")
    (hd : d ≠ "x") (v : 𝕜) :
    eval I (Function.update env "x" v) (affineSub c d) = env c + env d * v := by
  simp [affineSub, eval, Function.update, hc, hd]

theorem defined_affineSub (I : Interp 𝕜) (env : String → 𝕜) (c d : String) :
    Defined I env (affineSub c d) := by
  simp [affineSub, Defined]

/-- The assignment induced by `x ↦ c + d x` at `w` is the update at `c + d w`. -/
theorem subst_env_affine (I : Interp 𝕜) (env : String → 𝕜) {c d : String} (hc : c ≠ "x")
    (hd : d ≠ "x") (w : 𝕜) :
    Subst.env I (Function.update env "x" w) [("x", affineSub c d)] =
      Function.update env "x" (env c + env d * w) := by
  funext n
  by_cases hn : n = "x"
  · subst hn
    simp [Subst.env, Subst.apply, Subst.find?, eval_affineSub I env hc hd]
  · have : ("x" = n) = False := by simp [Ne.symm hn]
    simp [Subst.env, Subst.apply, Subst.find?, Ne.symm hn, eval, Function.update, hn]

/-- **Affine substitution.** -/
theorem antiderivSubst_affine {I : Interp 𝕜} {cs : List Cond} (H : Expr) {c d : String}
    (hc : c ≠ "x") (hd : d ≠ "x") (hdI : d ≠ "I1")
    (hd0 : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → env d ≠ 0) :
    AntiderivSubstHolds I "x" cs (H.subst [("x", affineSub c d)])
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var d) (.int (-1)))) (.var "I1"))
      [("I1", H)] [("I1", affineSub c d)] := by
  intro env hcs t hF
  have h0 := hd0 env hcs
  set U : 𝕜 → 𝕜 := fun v => env c + env d * v with hU
  have hσ := subst_env_affine I env hc hd
  -- The integrand at `w` is the residual integrand at `U w`.
  have hdefw : ∀ w, Defined I (Function.update env "x" w) (H.subst [("x", affineSub c d)]) →
      Defined I (Function.update env "x" (U w)) H := by
    intro w hw
    rw [defined_subst, hσ] at hw
    exact hw.1
  have hval : ∀ w, eval I (Function.update env "x" w) (H.subst [("x", affineSub c d)]) =
      eval I (Function.update env "x" (U w)) H := by
    intro w
    rw [eval_subst, hσ]
  have hsub : substAt I env [("I1", affineSub c d)] "x" "I1" t = U t := by
    simp [substAt, eval_affineSub I env hc hd, hU]
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    refine ⟨Filter.Eventually.of_forall fun w g hg => ?_, ?_⟩
    · simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hg
      subst hg
      exact defined_affineSub I _ c d
    · rw [hsub]
      -- `x = (u - c) / d` maps a neighbourhood of `U t` into one of `t`.
      have hinv : Tendsto (fun u => (u - env c) / env d) (𝓝 (U t)) (𝓝 t) := by
        have hcont : Continuous (fun u : 𝕜 => (u - env c) / env d) := by fun_prop
        have := hcont.tendsto (U t)
        rwa [show (U t - env c) / env d = t by simp [hU]; field_simp] at this
      filter_upwards [hinv.eventually hF] with u hu
      have hUu : U ((u - env c) / env d) = u := by simp [hU]; field_simp; ring
      simpa [hUu] using hdefw _ hu
  · intro Φ hΦ
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    rw [hsub] at hΦ
    refine ⟨Filter.Eventually.of_forall fun w => ?_, ?_⟩
    · simp [Defined, eval, substEnv, Function.update, hm1, h0, hd, hdI]
    · have hfun : (fun v => eval I (substEnv I env (([("I1", H)] : List (String × Expr)).map (·.1))
          [("I1", affineSub c d)] Φ "x" v)
          (.app2 .mul (.app2 .mul (.int 1) (.pow (.var d) (.int (-1)))) (.var "I1"))) =
          fun v => (env d)⁻¹ * Φ "I1" (U v) := by
        funext v
        simp [eval, substEnv, substAt, Function.update, hm1, hd, hdI, eval_affineSub I env hc hd, hU]
      rw [hfun, hval]
      have hL : HasDerivAt U (env d) t := by
        simpa [hU] using ((hasDerivAt_id t).const_mul (env d)).const_add (env c)
      have h := (hΦ.comp t hL).const_mul (env d)⁻¹
      convert h using 1
      · funext v
        simp
      · field_simp

end

end OSR.Toolkit
