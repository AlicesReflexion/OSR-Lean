module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp37Reciprocal
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp37Reciprocal_readTwo _root_.OSR.Toolkit.lp37Reciprocal_readNeg _root_.OSR.Toolkit.lp37Reciprocal_readInv _root_.OSR.Toolkit.lp37Reciprocal_readCast _root_.OSR.Toolkit.readAddTwo
open OSR OSR.Calculus Filter Topology

def reciprocal : Expr := .app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))

theorem invert {cs : List Cond} (F H : Expr)
    (step : ∀ (env : String → ℝ), (∀ g ∈ cs, g.Holds Interp.real env) → ∀ w : ℝ,
      Defined Interp.real (Function.update env "x" w) F →
      w ≠ 0 ∧ Defined Interp.real (Function.update env "x" w⁻¹) H ∧
      eval Interp.real (Function.update env "x" w⁻¹) H =
      eval Interp.real (Function.update env "x" w) F * w^2) :
    AntiderivSubstHolds Interp.real "x" cs F (.app2 .mul (.int (-1)) (.var "osrIntegral1"))
      [("osrIntegral1", H)] [("osrIntegral1", reciprocal)] := by
  intro env guards t source
  obtain ⟨ht, _, eqn⟩ := step env guards t source.self_of_nhds
  have invt : Tendsto (fun u : ℝ => u⁻¹) (𝓝 t⁻¹) (𝓝 t) := by
    have h : ContinuousAt (fun u : ℝ => u⁻¹) t⁻¹ := continuousAt_id.inv₀ (inv_ne_zero ht)
    simpa only [inv_inv] using h.tendsto
  have residual : ∀ᶠ u in 𝓝 t⁻¹, Defined Interp.real (Function.update env "x" u) H := by
    filter_upwards [invt source] with u hu
    simpa using (step env guards u⁻¹ hu).2.1
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [source] with v hv
      simpa [reciprocal, Defined, eval, Interp.real] using (step env guards v hv).1
    · simpa [substAt, reciprocal, eval, Interp.real] using residual
  · intro Φ hp
    constructor
    · filter_upwards with v
      trivial
    · have hp' := hp ("osrIntegral1", H) (by simp)
      have es : substAt Interp.real env [("osrIntegral1", reciprocal)] "x" "osrIntegral1" t = t⁻¹ := by
        simp [substAt, reciprocal, eval, Interp.real]
      change HasDerivAt (Φ "osrIntegral1")
        (eval Interp.real (Function.update env "x" (substAt Interp.real env _ "x" "osrIntegral1" t)) H)
        (substAt Interp.real env _ "x" "osrIntegral1" t) at hp'
      rw [es] at hp'
      have hd := (hp'.comp t ((hasDerivAt_id' t).inv ht)).neg
      convert hd using 1
      · ext v
        simp [substEnv, substAt, reciprocal, eval, Interp.real]
      · change _ = -(eval Interp.real (Function.update env "x" t⁻¹) H * (-1/t^2))
        rw [eqn]
        field_simp

end

end OSR.Toolkit
