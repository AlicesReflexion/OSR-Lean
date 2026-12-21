module

public import OSR.Calculus
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationNum1.Provenance
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_8.Proofs1
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi678r13IntegerRate_real : Rubi.S6_7_8.rule15_nondegenerate_proposal.Holds .real := by
  intro env hc
  exact Rubi.S6_7_8.rule15_nondegenerate_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

theorem rubi678r14IntegerRate_real : Rubi.S6_7_8.rule16_nondegenerate_proposal.Holds .real := by
  intro env hc
  exact Rubi.S6_7_8.rule16_nondegenerate_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

end

end OSR.Toolkit
