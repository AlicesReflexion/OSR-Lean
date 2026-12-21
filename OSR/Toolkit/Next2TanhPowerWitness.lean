module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C7.S7_3_2.Proofs
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample (s : String) : ℝ := if s="m" then 0 else 1

def next2TanhPowerWitness_Admits (R : CRule) (t : ℝ) : Prop :=
  (∀ k ∈ R.conditions, k.Holds Interp.real _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample) ∧
  ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample "x" v) R.body

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "proveSample" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> first | assumption | positivity | constructor <;> linarith))

theorem rubi732r15Nondeg_admissible : next2TanhPowerWitness_Admits Rubi.S7_3_2.rule19_nondegenerate 0 := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · proveSample (norm_num [Rubi.S7_3_2.rule19_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample, i0, i1, im1, Cond.Holds])
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with v hv
    obtain ⟨hl,hr⟩ := hv
    proveSample (norm_num [Rubi.S7_3_2.rule19_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample, i0, i1, im1])

theorem rubi732r15Nondeg_endpoints : ∀ v : ℝ, v=1 ∨ v = -1 → ¬ Defined Interp.real (Function.update _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample "x" v) Rubi.S7_3_2.rule19_nondegenerate.body := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  intro v hv
  rcases hv with rfl | rfl <;> norm_num [Rubi.S7_3_2.rule19_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample, i0, i1, im1]

theorem rubi732r16Nondeg_admissible : next2TanhPowerWitness_Admits Rubi.S7_3_2.rule20_nondegenerate 2 := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · proveSample (norm_num [Rubi.S7_3_2.rule20_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample, i0, i1, im1, Cond.Holds])
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with v hv
    have hpos : 0<v := by linarith
    have lo : -1<v⁻¹ := lt_trans (by norm_num) (inv_pos.mpr hpos)
    have hi : v⁻¹<1 := (inv_lt_one₀ hpos).mpr hv
    proveSample (norm_num [Rubi.S7_3_2.rule20_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample, i0, i1, im1, hpos.ne', lo, hi])

theorem rubi732r16Nondeg_endpoints : ∀ v : ℝ, v=1 ∨ v = -1 → ¬ Defined Interp.real (Function.update _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample "x" v) Rubi.S7_3_2.rule20_nondegenerate.body := by
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  intro v hv
  rcases hv with rfl | rfl <;> norm_num [Rubi.S7_3_2.rule20_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2TanhPowerWitness.Helpers.sample, i0, i1, im1]

end

end OSR.Toolkit
