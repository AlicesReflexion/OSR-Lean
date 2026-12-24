module

public import OSR.Toolkit.MathlibImports
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Toolkit.Witnesses.SampleValues
public import OSR.Toolkit.Witnesses.Applies

@[expose] public section
noncomputable section

/-! Points where rules 19 and 20 of section 4.3.9 apply. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem sample13 (R : Type) [NontriviallyNormedField R] [CharZero R] (I : Interp R)
    (phase : R) (near : ∀ᶠ w in 𝓝 phase, I.tanDefined w) :
    finalScaledAngleWitness_Feasible I Rubi.S4_3_9.rule19_nondegenerate (_root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample phase) 0 := by
  have it := (I.toInt?_eq (2:R) 2).2 (by norm_num)
  have io := (I.toInt?_eq (1:R) 1).2 (by norm_num)
  constructor
  · norm_num [Rubi.S4_3_9.rule19_nondegenerate, Cond.Holds, Defined, eval, _root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample,it,io]
  · have near0 : ∀ᶠ w in 𝓝 (0:R), I.tanDefined (phase+w) := by
      have c : Tendsto (fun w:R => phase+w) (𝓝 0) (𝓝 phase) := by
        have cont : ContinuousAt (fun w:R => phase+w) 0 := continuousAt_const.add continuousAt_id
        simpa using cont.tendsto
      exact c.eventually near
    filter_upwards [near0] with w hw
    norm_num [Rubi.S4_3_9.rule19_nondegenerate,Defined,eval,_root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample,it,io,hw]

theorem sample14 (R : Type) [NontriviallyNormedField R] [CharZero R] (I : Interp R)
    (phase : R) (near : ∀ᶠ w in 𝓝 phase, (I.fnDefined .cot) w) :
    finalScaledAngleWitness_Feasible I Rubi.S4_3_9.rule20_nondegenerate (_root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample phase) 0 := by
  have it := (I.toInt?_eq (2:R) 2).2 (by norm_num)
  have io := (I.toInt?_eq (1:R) 1).2 (by norm_num)
  constructor
  · norm_num [Rubi.S4_3_9.rule20_nondegenerate, Cond.Holds, Defined, eval, _root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample,it,io]
  · have near0 : ∀ᶠ w in 𝓝 (0:R), (I.fnDefined .cot) (phase+w) := by
      have c : Tendsto (fun w:R => phase+w) (𝓝 0) (𝓝 phase) := by
        have cont : ContinuousAt (fun w:R => phase+w) 0 := continuousAt_const.add continuousAt_id
        simpa using cont.tendsto
      exact c.eventually near
    filter_upwards [near0] with w hw
    norm_num [Rubi.S4_3_9.rule20_nondegenerate,Defined,eval,_root_.OSR.Handoff.FinalScaledAngleWitness.Helpers.sample,it,io,hw]

end

end OSR.Toolkit
