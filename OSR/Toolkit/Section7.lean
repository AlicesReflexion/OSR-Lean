module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Over `ℝ`, the exponential of a multiple of `artanh` is a quotient of powers. -/
structure ArtanhExp (I : Interp 𝕜) (P : PowerExt I) : Prop where
  int : ∀ u q, I.fnDefined .arctanh u → P.powDefined (1 + u) q ∧ P.powDefined (1 + -u) q ∧
    I.exp (2 * q * I.fn .arctanh u) = P.pow (1 + u) q * (P.pow (1 + -u) q)⁻¹
  odd : ∀ u q, I.fnDefined .arctanh u → P.powDefined (1 + u) (q + 1) ∧
    P.powDefined (1 + -u) q ∧ I.rootDefined (1 + -(u ^ 2)) 2 ∧ I.root (1 + -(u ^ 2)) 2 ≠ 0 ∧
    I.exp ((2 * q + 1) * I.fn .arctanh u) =
      P.pow (1 + u) (q + 1) * (P.pow (1 + -u) q * I.root (1 + -(u ^ 2)) 2)⁻¹
  split : ∀ c u p q, I.fnDefined .arctanh u → P.powDefined (c * (1 + -(u ^ 2))) p →
    P.powDefined (1 + -u) (p + -q) ∧ P.powDefined (1 + u) (p + q) ∧ P.powDefined c p ∧
    P.pow (c * (1 + -(u ^ 2))) p * I.exp (2 * q * I.fn .arctanh u) =
      P.pow c p * (P.pow (1 + -u) (p + -q) * P.pow (1 + u) (p + q))

theorem artanh_parts {u : ℝ} (h : Interp.real.fnDefined .arctanh u) :
    0 < 1 + u ∧ 0 < 1 + -u ∧ 0 < 1 + -(u ^ 2) ∧ 1 + -(u ^ 2) = (1 + u) * (1 + -u) ∧
    ∀ q : ℝ, Real.exp (2 * q * Interp.real.fn .arctanh u) = (1 + u) ^ q * ((1 + -u) ^ q)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := InvValues.real.arctanh_ln u h
  have h1 : 0 < 1 + u := by linarith [(show -1 < u ∧ u < 1 from h).1]
  have h2 : 0 < 1 + -u := by linarith [(show -1 < u ∧ u < 1 from h).2]
  have h4 : 1 + -(u ^ 2) = (1 + u) * (1 + -u) := by ring
  refine ⟨h1, h2, h4 ▸ mul_pos h1 h2, h4, fun q => ?_⟩
  rw [h3, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  show 2 * q * (2⁻¹ * Real.log (1 + u) + -(2⁻¹ * Real.log (1 + -u))) = _
  ring

end

end OSR.Toolkit
