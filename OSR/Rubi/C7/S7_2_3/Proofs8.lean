module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_3.Stated
public import OSR.Toolkit.LogarithmOverRoot

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.3: `1/(√(d + e x²) (a + b arccosh(c x)))`, also with `√(d₁ + e₁ x) √(d₂ + e₂ x)` -/

namespace OSR.Rubi.S7_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `ln|u|` for `ln(u)`. -/
def rule3_real_form : CRule := {rule3 with
  id := rule3.id ++ "_real_form"
  offCutComplex := []
  result := .app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))
      (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
    (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))))}

/-- The heads `rule3_real_form` uses. -/
def rule3_real_form.heads : List OSR.HeadSem := []

theorem rule3_real_form_v2fractional_real : CRule.HoldsFX rule3_real_form.heads rule3_real_form .real := by
  refine ⟨by simp [Supported, rule3_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule3_real_form, rule3] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := Laws.realWith E
  have ic := invCalc_realWith E
  have hh := CoshCalc.realWith E
  obtain ⟨⟨hr, -⟩, h3⟩ := hF.self_of_nhds
  have hN := hF.mono fun v hv => hv.1.2
  obtain ⟨-, -, -, k3⟩ := hh.factors L c0 hN
  have s1 := hh.root_slope ic L c0 hN
  have s2 := quadratic_root_slope hh ic L c0 hN he hr (root_arg_ne L hr (left_ne_zero_of_mul h3))
  refine ⟨_, _, (LogOn.abs E).over_root s1 s2 k3 b0 c0 (right_ne_zero_of_mul h3), by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨hr, h2⟩, h3⟩ := hv
  obtain ⟨g1, g2, -⟩ := hh.root _ h2
  exact ⟨⟨mul_ne_zero b0 c0, ⟨g2, g1⟩, hr, left_ne_zero_of_mul h3⟩, ⟨h2, absDefined_real _ _⟩,
    (lnDefined_abs_real _ _).2 (right_ne_zero_of_mul h3)⟩

theorem rule3_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule3.conditions
    rule3.body rule3.offCutComplex :=
  cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
    simp only [rule3, List.not_mem_nil] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0⟩ := hc
    have L := Laws.complexWith E
    have hh := CoshCalc.complexWith E
    refine ⟨fun v => env "b" * (env "c" * ((Interp.complex.withExt E).root (1 + env "c" * v) 2 *
      (Interp.complex.withExt E).root (-1 + env "c" * v) 2)⁻¹), hF.eventually_nhds.mono fun v hv => ?_⟩
    obtain ⟨-, k2, -, k3⟩ := hh.factors L c0 (hv.mono fun w hw => hw.1.2)
    exact ⟨hv.self_of_nhds.1.2, (k3.const_mul (env "b")).const_add (env "a"), mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero k2))⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule3.heads]) (fun E _ => rule3_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule3, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := Laws.offLog E
  have ic : InvCalc (offLog E) := invCalc_offLog E
  have hh := CoshCalc.offLog E
  obtain ⟨⟨⟨hr, -⟩, h3⟩, hS⟩ := hF.self_of_nhds
  have hN := hF.mono fun v hv => hv.1.1.2
  obtain ⟨-, -, -, k3⟩ := hh.factors L c0 hN
  have s1 := hh.root_slope ic L c0 hN
  have s2 := quadratic_root_slope hh ic L c0 hN he hr (root_arg_ne L hr (left_ne_zero_of_mul h3))
  refine ⟨_, _, (LogOn.offLog E).over_root s1 s2 k3 b0 c0 hS, by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨⟨hr, h2⟩, h3⟩, hS⟩ := hv
  obtain ⟨g1, g2, -⟩ := hh.root _ h2
  exact ⟨⟨mul_ne_zero b0 c0, ⟨g2, g1⟩, hr, left_ne_zero_of_mul h3⟩, h2, hS⟩

/-- `ln|u|` for `ln(u)`. -/
def rule4_source_real_form : CRule := {rule4_source with
  id := rule4_source.id ++ "_real_form"
  offCutComplex := []
  result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))
      (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))
        (.pow (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.int (-1)))))
      (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))
        (.pow (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2)) (.int (-1)))))
    (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))))}

/-- The heads `rule4_source_real_form` uses. -/
def rule4_source_real_form.heads : List OSR.HeadSem := []

theorem rule4_source_real_form_v2fractional_real : CRule.HoldsFX rule4_source_real_form.heads rule4_source_real_form .real := by
  refine ⟨by simp [Supported, rule4_source_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule4_source_real_form, rule4_source] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he₁, he₂, b0, c0⟩ := hc
  have L := Laws.realWith E
  have ic := invCalc_realWith E
  have hh := CoshCalc.realWith E
  obtain ⟨⟨⟨hr₁, hr₂⟩, -⟩, h3⟩ := hF.self_of_nhds
  have hN := hF.mono fun v hv => hv.1.2
  obtain ⟨-, -, -, k3⟩ := hh.factors L c0 hN
  have s1 := hh.root_slope ic L c0 hN
  have s2 := split_root_slope hh ic L c0 hN he₁ he₂ hr₁ hr₂
    (root_arg_ne L hr₁ (left_ne_zero_of_mul (left_ne_zero_of_mul h3))) (root_arg_ne L hr₂ (right_ne_zero_of_mul (left_ne_zero_of_mul h3)))
  refine ⟨_, _, (LogOn.abs E).over_root s1 s2 k3 b0 c0 (right_ne_zero_of_mul h3), by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul, mul_inv]; ring⟩⟩
  obtain ⟨⟨⟨hr₁, hr₂⟩, h2⟩, h3⟩ := hv
  obtain ⟨g1, g2, -⟩ := hh.root _ h2
  exact ⟨⟨⟨mul_ne_zero b0 c0, g2, hr₁, left_ne_zero_of_mul (left_ne_zero_of_mul h3)⟩, g1, hr₂, right_ne_zero_of_mul (left_ne_zero_of_mul h3)⟩, ⟨h2, absDefined_real _ _⟩,
    (lnDefined_abs_real _ _).2 (right_ne_zero_of_mul h3)⟩

theorem rule4_source_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule4_source.conditions
    rule4_source.body rule4_source.offCutComplex :=
  cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
    simp only [rule4_source, List.not_mem_nil] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he₁, he₂, b0, c0⟩ := hc
    have L := Laws.complexWith E
    have hh := CoshCalc.complexWith E
    refine ⟨fun v => env "b" * (env "c" * ((Interp.complex.withExt E).root (1 + env "c" * v) 2 *
      (Interp.complex.withExt E).root (-1 + env "c" * v) 2)⁻¹), hF.eventually_nhds.mono fun v hv => ?_⟩
    obtain ⟨-, k2, -, k3⟩ := hh.factors L c0 (hv.mono fun w hw => hw.1.2)
    exact ⟨hv.self_of_nhds.1.2, (k3.const_mul (env "b")).const_add (env "a"), mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero k2))⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rule4_source_v2fractional_complex : CRule.HoldsFX rule4_source.heads rule4_source .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule4_source.heads]) (fun E _ => rule4_source_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule4_source, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he₁, he₂, b0, c0⟩ := hc
  have L := Laws.offLog E
  have ic : InvCalc (offLog E) := invCalc_offLog E
  have hh := CoshCalc.offLog E
  obtain ⟨⟨⟨⟨hr₁, hr₂⟩, -⟩, h3⟩, hS⟩ := hF.self_of_nhds
  have hN := hF.mono fun v hv => hv.1.1.2
  obtain ⟨-, -, -, k3⟩ := hh.factors L c0 hN
  have s1 := hh.root_slope ic L c0 hN
  have s2 := split_root_slope hh ic L c0 hN he₁ he₂ hr₁ hr₂
    (root_arg_ne L hr₁ (left_ne_zero_of_mul (left_ne_zero_of_mul h3))) (root_arg_ne L hr₂ (right_ne_zero_of_mul (left_ne_zero_of_mul h3)))
  refine ⟨_, _, (LogOn.offLog E).over_root s1 s2 k3 b0 c0 hS, by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul, mul_inv]; ring⟩⟩
  obtain ⟨⟨⟨⟨hr₁, hr₂⟩, h2⟩, h3⟩, hS⟩ := hv
  obtain ⟨g1, g2, -⟩ := hh.root _ h2
  exact ⟨⟨⟨mul_ne_zero b0 c0, g2, hr₁, left_ne_zero_of_mul (left_ne_zero_of_mul h3)⟩, g1, hr₂, right_ne_zero_of_mul (left_ne_zero_of_mul h3)⟩, h2, hS⟩

end OSR.Rubi.S7_2_3
