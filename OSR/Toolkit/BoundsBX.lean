module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_12.Proofs4
public import OSR.Rubi.C4.S4_1_2_2.Proofs1
public import OSR.Toolkit.IntegrationRec193
public import OSR.Toolkit.IntegrationRec3
public import OSR.Toolkit.LocalSimp.BoundsBX
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.int_neg2 _root_.OSR.Toolkit.int_neg1 _root_.OSR.Toolkit.int_3 _root_.OSR.Toolkit.int_2 _root_.OSR.Toolkit.int_1 _root_.OSR.Toolkit.int_0
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    recEnv, Real.sin_pi_div_two, Real.sqrt_pos])

theorem rubi_4_1_12_r83_refuted_complex : ¬ Rubi.S4_1_12.rule95.Holds .complex := by
  apply Rubi.S4_1_12.badOutput Interp.complex Rubi.S4_1_12.rule95 Rubi.S4_1_12.sineEnv 1
  · intro i hi
    simp only [Rubi.S4_1_12.rule95, rubi4112r83, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at Rubi.S4_1_12.rule95 rubi4112r83 Rubi.S4_1_12.sineEnv Interp.complex
  · apply Eventually.of_forall
    intro w
    defined_at Rubi.S4_1_12.rule95 rubi4112r83 Rubi.S4_1_12.sineEnv Interp.complex
  · intro Φ
    defined_at Rubi.S4_1_12.rule95 rubi4112r83 Rubi.S4_1_12.sineEnv Interp.complex

theorem rubi_4_1_12_r84_refuted_complex : ¬ Rubi.S4_1_12.rule96.Holds .complex := by
  apply Rubi.S4_1_12.badOutput Interp.complex Rubi.S4_1_12.rule96 Rubi.S4_1_12.sineEnv 1
  · intro i hi
    simp only [Rubi.S4_1_12.rule96, rubi4112r84, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at Rubi.S4_1_12.rule96 rubi4112r84 Rubi.S4_1_12.sineEnv Interp.complex
  · apply Eventually.of_forall
    intro w
    defined_at Rubi.S4_1_12.rule96 rubi4112r84 Rubi.S4_1_12.sineEnv Interp.complex
  · intro Φ
    defined_at Rubi.S4_1_12.rule96 rubi4112r84 Rubi.S4_1_12.sineEnv Interp.complex

theorem rubi_4_1_2_2_r3_refuted_complex : ¬ Rubi.S4_1_2_2.rule3_listRule3.Holds .complex := by
  apply Rubi.S4_1_12.badOutput Interp.complex Rubi.S4_1_2_2.rule3_listRule3 Rubi.S4_1_2_2.cosineEnv 1
  · intro i hi
    simp only [Rubi.S4_1_2_2.rule3_listRule3, rubi4122r3, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · defined_at Rubi.S4_1_2_2.rule3_listRule3 rubi4122r3 Rubi.S4_1_2_2.cosineEnv Interp.complex
  · apply Eventually.of_forall
    intro w
    defined_at Rubi.S4_1_2_2.rule3_listRule3 rubi4122r3 Rubi.S4_1_2_2.cosineEnv Interp.complex
  · intro Φ
    defined_at Rubi.S4_1_2_2.rule3_listRule3 rubi4122r3 Rubi.S4_1_2_2.cosineEnv Interp.complex

end

end OSR.Toolkit
