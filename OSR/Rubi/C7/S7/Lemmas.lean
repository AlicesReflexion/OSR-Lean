module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.HyperbolicPullback
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem affine (F H : Expr) (cs : List Cond) (hd : Cond.ne (.var "d") (.int 0) ∈ cs)
    (hchange : ∀ env : String → ℂ, env "d" ≠ 0 → ∀ v : ℂ,
      let u := env "c" + env "d" * v
      (Defined Interp.complex (Function.update env "x" v) F →
        Defined Interp.complex (Function.update env "x" u) H) ∧
      eval Interp.complex (Function.update env "x" u) H = eval Interp.complex (Function.update env "x" v) F) :
    AntiderivSubstHolds Interp.complex "x" cs F Toolkit.answer [("I1", H)] [("I1", Toolkit.coordinate)] := by
  intro env hc t hF
  have hne : env "d" ≠ 0 := by simpa [Cond.Holds, Defined, eval] using hc _ hd
  have hsub (w : ℂ) : substAt Interp.complex env [("I1", Toolkit.coordinate)] "x" "I1" w =
      env "c" + env "d" * w := by simp [Toolkit.coordinate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp at hg
      subst g
      simp [Toolkit.coordinate, Defined]
    · rw [hsub]
      have hinv : Tendsto (fun u : ℂ => (u - env "c") / env "d")
          (𝓝 (env "c" + env "d" * t)) (𝓝 t) := by
        have h : ContinuousAt (fun u : ℂ => (u - env "c") / env "d") (env "c" + env "d" * t) := by fun_prop
        simpa [hne] using h.tendsto
      filter_upwards [hinv.eventually hF] with u hu
      have h := (hchange env hne _).1 hu
      rw [show env "c" + env "d" * ((u - env "c") / env "d") = u by field_simp; ring] at h
      exact h
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [Toolkit.answer, Defined, eval, substEnv, Toolkit.hyperbolicPullback_readInv, hne]
    · have h := hΦ ("I1", H) (by simp)
      simp only [hsub, (hchange env hne t).2] at h
      have hg : HasDerivAt (fun w : ℂ => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      have chain := (h.comp t hg).const_mul (env "d")⁻¹
      have he : (fun w => eval Interp.complex
          (substEnv Interp.complex env ([("I1", H)].map (·.1)) [("I1", Toolkit.coordinate)] Φ "x" w) Toolkit.answer) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [Toolkit.answer, substEnv, hsub, eval, Toolkit.hyperbolicPullback_readInv]
      rw [he]
      apply chain.congr_deriv
      field_simp

theorem cancel (env : String → ℂ) (hd : env "d" ≠ 0) (w : ℂ) :
    (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
  field_simp
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

theorem real_ordb : (∀ a, Interp.real.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
    ∀ a, Interp.real.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0 := by
  refine ⟨fun a (h : a < -2) => ⟨?_, ?_, ?_⟩, fun a (h : 2 < a) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

end

end OSR.Rubi.S7
