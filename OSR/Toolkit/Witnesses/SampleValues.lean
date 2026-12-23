module

public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! Sample values of the coefficients, and bounds at the sample points, that several files of checks use. -/

namespace OSR.Lp49AlgebraKernels

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

/-- Environment slots v and Fx can vary with the argument along with the
weight u. A locally constant coefficient suffices for the transformed primitive. -/
theorem varying_recurrence {K : Type} [NontriviallyNormedField K] {I : Interp K}
    {cs : List Cond} {F H C : Expr} (cert : WeightedStep I cs F H C)
    (ρ : K → String → K) (U : K → K) (t L : K)
    (gs : ∀ᶠ z in 𝓝 t, ∀ c ∈ cs, c.Holds I (ρ z))
    (src : ∀ᶠ z in 𝓝 t, Defined I (weightedEnv (ρ z) z (U z)) F)
    (coeff : ∀ᶠ z in 𝓝 t, eval I (ρ z) C=L) :
    (∀ᶠ z in 𝓝 t, Defined I (ρ z) C ∧ Defined I (weightedEnv (ρ z) z (U z)) H) ∧
    ∀ Φ : K → K, HasDerivAt Φ (eval I (weightedEnv (ρ t) t (U t)) H) t →
      HasDerivAt (fun z=>eval I (ρ z) C*Φ z) (eval I (weightedEnv (ρ t) t (U t)) F) t := by
  refine ⟨?_,?_⟩
  · filter_upwards [gs,src] with z g s
    exact ⟨(cert _ g _ _ s).1,(cert _ g _ _ s).2.1⟩
  · intro Φ deriv
    rw [(cert _ gs.self_of_nhds _ _ src.self_of_nhds).2.2,coeff.self_of_nhds]
    exact (deriv.const_mul L).congr_of_eventuallyEq (coeff.mono (fun z h=> congrArg (fun y=> y * Φ z) h))

end

end OSR.Lp49AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def lp54AngleDomains_sample {K : Type} [OfNat K 2] [One K] [Zero K] (s : String) : K :=
  if s="c" then 2 else if s="a" ∨ s="u" then 1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def _root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample {R : Type} [Field R] (phase : R) (k : String) : R :=
  if k = "n2" then 2 else if k = "d" then phase else 1

end

section
open OSR OSR.Calculus Filter Topology

theorem realNear : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ w≠0 ∧ 0<2*w ∧
    -1 < (2*w)⁻¹ ∧ (2*w)⁻¹ < 1 := by
  filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
  have pos : 0<w := by linarith
  have hp : 1<2*w := by linarith
  have hq : 0<(2*w)⁻¹ := by positivity
  exact ⟨pos,pos.ne',by linarith,by linarith,inv_lt_one_of_one_lt₀ hp⟩

theorem bounds {u:ℝ} (h:1<u) : u≠0 ∧ -1<u⁻¹ ∧ u⁻¹<1 := by
  have pos : 0 < u := by linarith
  exact ⟨pos.ne',by have := inv_pos.mpr pos; linarith,inv_lt_one_of_one_lt₀ h⟩

end

section
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic

def inverseSample (sgn : ℤ) (key : String) : ℝ :=
  if key="e" then sgn else if key="e2" then -1 else 1

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K]
open Filter Topology

/-- Wildcards may vary with x. The guard and the source domain are checked
pointwise in the same environment. -/
def Varying (r : CRule) : Prop :=
  ∀ (ρ : ℝ → String → ℝ) (U : ℝ → ℝ) (t : ℝ),
    (∀ᶠ z in 𝓝 t, ∀ c ∈ r.conditions, c.Holds Interp.real (ρ z)) →
    (∀ᶠ z in 𝓝 t, Defined Interp.real (weightedEnv (ρ z) z (U z)) r.body) →
    (∀ᶠ z in 𝓝 t, Defined Interp.real (weightedEnv (ρ z) z (U z)) r.integrals[0]!.2) ∧
    ∀ Φ : ℝ → ℝ, HasDerivAt Φ (eval Interp.real (weightedEnv (ρ t) t (U t)) r.integrals[0]!.2) t →
      HasDerivAt Φ (eval Interp.real (weightedEnv (ρ t) t (U t)) r.body) t

theorem varying (r : CRule)
    (step : WeightedStep Interp.real r.conditions r.body r.integrals[0]!.2 (.int 1)) :
    Varying r := by
  intro ρ U t gs src
  have result := varying_recurrence step ρ U t 1 gs src (Eventually.of_forall (fun _ => by simp [eval]))
  simpa [Defined,eval] using result

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real : String → ℝ
  | _ => 1

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p479r49real : String → ℝ
  | "a" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def param (m n : ℤ) : String → ℝ
  | "m" => m | "n" => n | _ => 1

end

end OSR.Toolkit
