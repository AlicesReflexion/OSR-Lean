module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseSine

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none
open OSR.IntegrationNum1 OSR OSR.Calculus Filter Topology

theorem feasible {r : CRule} {ρ : String → ℝ} (h : Toolkit.lp37HalfExponent_Admits r ρ) :
    (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
    ∀ᶠ t in 𝓝 (1 / 2 : ℝ), Defined Interp.real (Function.update ρ "x" t) r.body := by
  refine ⟨h.1,?_⟩
  filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)] with t ht
  exact h.2 t ht

end

end OSR.Rubi.S5_1_4
