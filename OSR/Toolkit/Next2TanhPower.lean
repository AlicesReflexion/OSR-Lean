module

public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.ReauthRealDerivatives
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

theorem nonpolar {q : ℝ} (h : (-1<q ∧ q<1) ∨ (-1<q⁻¹ ∧ q⁻¹<1)) :
    1-q^2 ≠ 0 := by
  intro hh
  have hp : (q-1)*(q+1)=0 := by linarith [sq q, mul_add (q-1) q 1, sub_mul q 1 q]
  rcases mul_eq_zero.mp hp with hq | hq
  · have : q=1 := by linarith
    norm_num [this] at h
  · have : q = -1 := by linarith
    norm_num [this] at h

end

end OSR.Toolkit
