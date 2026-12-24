module

public import OSR.Rubi.C9.S9_3.Stated4
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `∫ q y'/y dx = q ln(k y)` for an unknown function `y`

Over ℝ the result is `q ln|k y|`, which has a value where the integrand has one. Over ℂ the points where `k y` is
on the branch cut are left out; there `y` must not be constant, because then `k y` can be on the cut everywhere. -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule5` over ℝ for both signs of `k y`. -/
def rule5_both_signs : CRule := {rule5 with
  id := rule5.id ++ "_both_signs"
  result := .app2 .mul (.var "q") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [.var "q"])) (.fn "y" (.args [.var "x"])))))}

noncomputable def rule5_both_signs.heads : List OSR.HeadSem := [OSR.Heads.derivative]

theorem rule5_both_signs_v2fractional_real : CRule.HoldsFX rule5_both_signs.heads rule5_both_signs .real :=
  ⟨by simp [Supported, rule5_both_signs.heads, Heads.derivative], fun E hE => by
    have rd := readsDerivative_real (by simp [rule5_both_signs.heads]) hE
    refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
    simp only [rule5_both_signs, rule5] at hc hF ⊢
    read_powers at hc hF ⊢
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (Interp.real.withExt E).ext.fn "y" [v]) ((Interp.real.withExt E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (Interp.real.withExt E).ext.fn "y" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
    have h0 := hF.self_of_nhds.2.2
    refine ⟨_, _, ((Real.hasDerivAt_log (mul_ne_zero hc.2.2 h0)).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"),
      ?_, hF.mono fun v hv => ?_⟩
    · have := hc.2.2
      field_simp
    · rw [lnDefined_abs_real, ln_abs_real]
      exact ⟨⟨⟨⟨hc.2.1, hv.2.1⟩, trivial⟩, mul_ne_zero hc.2.2 hv.2.2⟩, rfl⟩⟩

/-- `rule5` over ℂ, off the branch cut, where `y` is not constant. -/
def rule5_nonconstant : CRule := {rule5 with
  id := rule5.id ++ "_nonconstant"
  conditions := rule5.conditions ++ [.pred Heads.nonconstantSymbol "x" (.args [.fn "y" (.args [.var "x"])]) (.args [])]
  offCutComplex := [.app2 .mul (.fn "k" (.args [.var "q"])) (.fn "y" (.args [.var "x"]))]}

noncomputable def rule5_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.nonconstant]

theorem rule5_nonconstant_v2fractional_complex : CRule.HoldsFX rule5_nonconstant.heads rule5_nonconstant .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule5_nonconstant, rule5])
    (by simp [Supported, rule5_nonconstant.heads, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => cutThin_of_varies fun env hc t hF e he => ?_) fun E hE env hc t hF hC => ?_
  all_goals
    have L := Laws.complexWith E
    have rd := readsDerivative_complex (by simp [rule5_nonconstant.heads]) hE
    replace hc := L.conds hc
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    simp only [rule5_nonconstant, rule5, List.cons_append, List.nil_append] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (Interp.complex.withExt E).ext.fn "y" [v]) ((Interp.complex.withExt E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (Interp.complex.withExt E).ext.fn "y" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
  · have rn := readsNonconstant_complex (by simp [rule5_nonconstant.heads]) hE
    obtain rfl := List.mem_singleton.1 he
    have hn : Varies t fun v => (Interp.complex.withExt E).ext.fn "y" [v] := Varies.of_nonconstant (k1.mono fun v hv => hv.differentiableAt)
      (by simpa using (rn _).1 hc.2.2.2 t (hF.mono fun v hv => by simpa using hv.2.1))
    refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, (hn.const_mul (c := (Interp.complex.withExt E).ext.fn "k" [env "q"]) (by tauto)).congr fun v => ?_⟩
    · rw [show rule5_nonconstant.x = "x" from rfl]
      read_powers
      exact ⟨hc.2.1.1, hv.2.1⟩
    · rw [(L.read _ _).1, show rule5_nonconstant.x = "x" from rfl]
      read_powers
  · replace hC := hC.mono fun v hv => (L.read _ _).1 ▸ hv _ (List.mem_singleton.2 rfl)
    read_powers at hC
    have h0 := hF.self_of_nhds.2.2
    have hk : (Interp.complex.withExt E).ext.fn "k" [env "q"] ≠ 0 := by tauto
    refine L.antideriv_at (((Complex.hasDerivAt_log hC.self_of_nhds).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"))
      ?_ (hF.mono fun v hv => ?_)
    · simp only [rule5_nonconstant, rule5]
      read_powers
      field_simp
    · simp only [rule5_nonconstant, rule5]
      read_powers
      exact ⟨⟨⟨hc.2.1.1, hv.2.1⟩, mul_ne_zero hk hv.2.2⟩, rfl⟩

/-- `rule6` over ℝ for both signs of `k y`. -/
def rule6_both_signs : CRule := {rule6 with
  id := rule6.id ++ "_both_signs"
  result := .app2 .mul (.var "q") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [.var "q"])) (.app2 .mul (.fn "y" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))))))}

noncomputable def rule6_both_signs.heads : List OSR.HeadSem := [OSR.Heads.derivative]

theorem rule6_both_signs_v2fractional_real : CRule.HoldsFX rule6_both_signs.heads rule6_both_signs .real :=
  ⟨by simp [Supported, rule6_both_signs.heads, Heads.derivative], fun E hE => by
    have rd := readsDerivative_real (by simp [rule6_both_signs.heads]) hE
    refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
    simp only [rule6_both_signs, rule6] at hc hF ⊢
    read_powers at hc hF ⊢
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (Interp.real.withExt E).ext.fn "y" [v] * (Interp.real.withExt E).ext.fn "w" [v]) ((Interp.real.withExt E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (Interp.real.withExt E).ext.fn "y" [v] * (Interp.real.withExt E).ext.fn "w" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
    have h0 := hF.self_of_nhds.2.2
    refine ⟨_, _, ((Real.hasDerivAt_log (mul_ne_zero hc.2.2 h0)).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"),
      ?_, hF.mono fun v hv => ?_⟩
    · have := hc.2.2
      field_simp
    · rw [lnDefined_abs_real, ln_abs_real]
      exact ⟨⟨⟨⟨hc.2.1, hv.2.1⟩, trivial⟩, mul_ne_zero hc.2.2 hv.2.2⟩, rfl⟩⟩

/-- `rule6` over ℂ, off the branch cut, where `y` is not constant. -/
def rule6_nonconstant : CRule := {rule6 with
  id := rule6.id ++ "_nonconstant"
  conditions := rule6.conditions ++ [.pred Heads.nonconstantSymbol "x" (.args [.app2 .mul (.fn "y" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))]) (.args [])]
  offCutComplex := [.app2 .mul (.fn "k" (.args [.var "q"])) (.app2 .mul (.fn "y" (.args [.var "x"])) (.fn "w" (.args [.var "x"])))]}

noncomputable def rule6_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.nonconstant]

theorem rule6_nonconstant_v2fractional_complex : CRule.HoldsFX rule6_nonconstant.heads rule6_nonconstant .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule6_nonconstant, rule6])
    (by simp [Supported, rule6_nonconstant.heads, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => cutThin_of_varies fun env hc t hF e he => ?_) fun E hE env hc t hF hC => ?_
  all_goals
    have L := Laws.complexWith E
    have rd := readsDerivative_complex (by simp [rule6_nonconstant.heads]) hE
    replace hc := L.conds hc
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    simp only [rule6_nonconstant, rule6, List.cons_append, List.nil_append] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (Interp.complex.withExt E).ext.fn "y" [v] * (Interp.complex.withExt E).ext.fn "w" [v]) ((Interp.complex.withExt E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (Interp.complex.withExt E).ext.fn "y" [v] * (Interp.complex.withExt E).ext.fn "w" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
  · have rn := readsNonconstant_complex (by simp [rule6_nonconstant.heads]) hE
    obtain rfl := List.mem_singleton.1 he
    have hn : Varies t fun v => (Interp.complex.withExt E).ext.fn "y" [v] * (Interp.complex.withExt E).ext.fn "w" [v] := Varies.of_nonconstant (k1.mono fun v hv => hv.differentiableAt)
      (by simpa using (rn _).1 hc.2.2.2 t (hF.mono fun v hv => by simpa using hv.2.1))
    refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, (hn.const_mul (c := (Interp.complex.withExt E).ext.fn "k" [env "q"]) (by tauto)).congr fun v => ?_⟩
    · rw [show rule6_nonconstant.x = "x" from rfl]
      read_powers
      exact ⟨hc.2.1.1, hv.2.1⟩
    · rw [(L.read _ _).1, show rule6_nonconstant.x = "x" from rfl]
      read_powers
  · replace hC := hC.mono fun v hv => (L.read _ _).1 ▸ hv _ (List.mem_singleton.2 rfl)
    read_powers at hC
    have h0 := hF.self_of_nhds.2.2
    have hk : (Interp.complex.withExt E).ext.fn "k" [env "q"] ≠ 0 := by tauto
    refine L.antideriv_at (((Complex.hasDerivAt_log hC.self_of_nhds).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"))
      ?_ (hF.mono fun v hv => ?_)
    · simp only [rule6_nonconstant, rule6]
      read_powers
      field_simp
    · simp only [rule6_nonconstant, rule6]
      read_powers
      exact ⟨⟨⟨hc.2.1.1, hv.2.1⟩, mul_ne_zero hk hv.2.2⟩, rfl⟩

end

end OSR.Rubi.S9_3
