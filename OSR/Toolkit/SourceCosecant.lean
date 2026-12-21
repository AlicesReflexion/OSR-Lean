module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem sourceCosecant_sameIntegrand {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜)
    {F H : Expr} {cs : List Cond}
    (pointwise : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F →
      Defined I (Function.update env "x" w) H ∧
        eval I (Function.update env "x" w) F = eval I (Function.update env "x" w) H) :
    AntiderivRecHolds I "x" cs F (.var "osrIntegral1") [("osrIntegral1", H)] := by
  intro env guards t source
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact source.mono fun w hw => (pointwise env guards w hw).1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    rw [(pointwise env guards t source.self_of_nhds).2]
    simpa [eval, recEnv] using slopes ("osrIntegral1", H) (by simp)

theorem cancelDenominator {𝕜 : Type} [Field 𝕜] (a b c u v : 𝕜) (hu : u ≠ 0)
    (hd : a + b * u⁻¹ + c * (v / u) ≠ 0) :
    b + a * u + c * v ≠ 0 ∧
      (a + b * u⁻¹ + c * (v / u))⁻¹ = u * (b + a * u + c * v)⁻¹ := by
  have eq : b + a*u + c*v = (a + b*u⁻¹ + c*(v/u))*u := by field_simp; ring
  rw [eq]
  exact ⟨mul_ne_zero hd hu, by field_simp⟩

theorem cancelCotangent {𝕜 : Type} [Field 𝕜] (a b u v : 𝕜) (hu : u ≠ 0)
    (h : v / u ≠ 0) : v ≠ 0 ∧ (a + b * u⁻¹)*(v/u)⁻¹ = (b+a*u)*v⁻¹ := by
  have hv := (div_ne_zero_iff.mp h).1
  exact ⟨hv, by field_simp; ring⟩

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem sourceCosecant_split (a b S : ℝ) (hs : S ≠ 0) : a+b*S⁻¹ = (b+a*S)/S := by field_simp; ring

end

end OSR.Toolkit
