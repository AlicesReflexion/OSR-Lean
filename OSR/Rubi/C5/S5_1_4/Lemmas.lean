module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp37HalfExponent
public import OSR.Toolkit.Lp37HalfExponent
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_4

section
attribute [local simp] _root_.OSR.Toolkit.read_zero _root_.OSR.Toolkit.lp37HalfExponent_read_two _root_.OSR.Toolkit.read_one _root_.OSR.Toolkit.read_negTwo _root_.OSR.Toolkit.read_negThree _root_.OSR.Toolkit.read_negOne _root_.OSR.Toolkit.lp37HalfExponent_readNegHalf _root_.OSR.Toolkit.lp37HalfExponent_readHalf
open OSR.IntegrationNum1 OSR OSR.Calculus Filter Topology

theorem feasible {r : CRule} {ρ : String → ℝ} (h : Toolkit.lp37HalfExponent_Admits r ρ) :
    (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
    ∀ᶠ t in 𝓝 (1 / 2 : ℝ), Defined Interp.real (Function.update ρ "x" t) r.body := by
  refine ⟨h.1,?_⟩
  filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)] with t ht
  exact h.2 t ht

end

end OSR.Rubi.S5_1_4
