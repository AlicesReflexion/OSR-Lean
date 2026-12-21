module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Rewrite
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp37Algebra
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp37Algebra_intTwo _root_.OSR.Toolkit.lp37Algebra_intOne _root_.OSR.Toolkit.lp37Algebra_intM _root_.OSR.Toolkit.intFour _root_.OSR.Toolkit.complexInv
open OSR OSR.Calculus Filter Topology

/-- A chain-rule instance with a neighbourhood check in the residual variable.
The inner derivative may vanish. -/
theorem chain {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {cs : List Cond}
    (F H g K : Expr) (hKx : "x" ∉ K.varList) (hKI : "osrIntegral1" ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) ∧
      (∀ᶠ u in 𝓝 (eval I (Function.update env "x" t) g), Defined I (Function.update env "x" u) H) ∧
      ∃ v, HasDerivAt (fun x => eval I (Function.update env "x" x) g) v t ∧
        eval I (Function.update env "x" t) F =
          eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H * v) :
    AntiderivSubstHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] [("osrIntegral1", g)] := by
  intro env hc t hF
  obtain ⟨hK, hg, hH, v, hd, heq⟩ := h env hc t hF
  have inv (w : 𝕜) (Φ : String → 𝕜 → 𝕜) :
      ∀ n ∈ K.varList, substEnv I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun e => hKx (e ▸ hn)
    have hi : n ≠ "osrIntegral1" := fun e => hKI (e ▸ hn)
    simp [substEnv, Function.update, hx, hi]
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    simpa [substAt] using And.intro hg hH
  · intro Φ hΦ
    simp [substAt] at hΦ
    constructor
    · apply Filter.Eventually.of_forall
      intro w
      exact ⟨(defined_congr I K (inv w Φ)).2 hK, trivial⟩
    · have eqfun : (fun w => eval I (substEnv I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w) (.app2 .mul K (.var "osrIntegral1"))) =
          fun w => eval I env K * Φ "osrIntegral1" (eval I (Function.update env "x" w) g) := by
        funext w
        simp only [eval, eval_congr I K (inv w Φ)]
        simp [substEnv, substAt]
      change HasDerivAt (fun w => eval I (substEnv I env ["osrIntegral1"] [("osrIntegral1", g)] Φ "x" w) _) _ _
      rw [eqfun, heq, mul_assoc]
      exact (hΦ.comp t hd).const_mul _

def lp37Algebra_coefficient : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37Algebra_intTwo _root_.OSR.Toolkit.lp37Algebra_intOne _root_.OSR.Toolkit.lp37Algebra_intM _root_.OSR.Toolkit.intFour _root_.OSR.Toolkit.complexInv
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem lp37Algebra_affineDeriv (a b t : ℝ) :
    HasDerivAt (fun x => a + b*x) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

theorem openPositive {f : ℝ → ℝ} {t : ℝ}
    (h : ContinuousAt f t) (p : 0 < f t) : ∀ᶠ u in 𝓝 t, 0 < f u :=
  h.eventually (Ioi_mem_nhds p)

theorem openNonzero {f : ℝ → ℝ} {t : ℝ}
    (h : ContinuousAt f t) (p : f t ≠ 0) : ∀ᶠ u in 𝓝 t, f u ≠ 0 :=
  h.eventually_ne p

end

end OSR.Toolkit
