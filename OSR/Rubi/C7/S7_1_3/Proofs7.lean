module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_3.Stated
public import OSR.Toolkit.LogarithmOverRoot

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.3: `1/(√(d + e x²) (a + b arcsinh(c x)))` -/

namespace OSR.Rubi.S7_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `ln|u|` for `ln(u)`. -/
def rule2_real_form : CRule := {rule2 with
  id := rule2.id ++ "_real_form"
  offCutComplex := []
  result := .app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))
    (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))
      (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
    (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))))}

/-- The heads `rule2_real_form` uses. -/
def rule2_real_form.heads : List OSR.HeadSem := []

theorem rule2_real_form_v2fractional_real : CRule.HoldsFX rule2_real_form.heads rule2_real_form .real := by
  refine ⟨by simp [Supported, rule2_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule2_real_form, rule2] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := Laws.realWith E
  have ic := invCalc_realWith E
  obtain ⟨⟨hr, h2⟩, h3⟩ := hF.self_of_nhds
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_arcsinh_mul ic h2
  obtain ⟨r, s1, s2⟩ := sinh_root_slopes L he k1 k2 hr (root_arg_ne L hr (left_ne_zero_of_mul h3))
  refine ⟨_, _, (LogOn.abs E).over_root s1 s2 k3 b0 c0 (right_ne_zero_of_mul h3), by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨hr, h2⟩, h3⟩ := hv
  exact ⟨⟨mul_ne_zero b0 c0, (hasDerivAt_arcsinh_mul ic h2).1, hr, left_ne_zero_of_mul h3⟩, ⟨h2, absDefined_real _ _⟩,
    (lnDefined_abs_real _ _).2 (right_ne_zero_of_mul h3)⟩

theorem rule2_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule2.conditions
    rule2.body rule2.offCutComplex :=
  cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
    simp only [rule2, List.not_mem_nil] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0⟩ := hc
    have ic := invCalc_complexWith E
    have L := Laws.complexWith E
    refine ⟨fun v => env "b" * (env "c" * ((Interp.complex.withExt E).root (1 + env "c" ^ 2 * v ^ 2) 2)⁻¹),
      hF.mono fun v hv => ?_⟩
    obtain ⟨⟨hr, h2⟩, h3⟩ := hv
    obtain ⟨k1, k2, k3⟩ := hasDerivAt_arcsinh_mul ic h2
    exact ⟨h2, (k3.const_mul (env "b")).const_add (env "a"), mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero (L.root_ne k1 k2)))⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule2.heads]) (fun E _ => rule2_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule2, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := Laws.offLog E
  have ic : InvCalc (offLog E) := invCalc_offLog E
  obtain ⟨⟨⟨hr, h2⟩, h3⟩, hS⟩ := hF.self_of_nhds
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_arcsinh_mul ic h2
  obtain ⟨r, s1, s2⟩ := sinh_root_slopes L he k1 k2 hr (root_arg_ne L hr (left_ne_zero_of_mul h3))
  refine ⟨_, _, (LogOn.offLog E).over_root s1 s2 k3 b0 c0 hS, by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨⟨hr, h2⟩, h3⟩, hS⟩ := hv
  exact ⟨⟨mul_ne_zero b0 c0, (hasDerivAt_arcsinh_mul ic h2).1, hr, left_ne_zero_of_mul h3⟩, h2, hS⟩

end OSR.Rubi.S7_1_3
