module

public import OSR.Rubi.C9.S9_1.Stated
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.SubstitutionInterior

@[expose] public section
noncomputable section

/-! # Rubi section 9.1: `∫ (f' g - f g') / (f g) dx = ln(f / g)`

Over ℝ the result is `ln |f / g|`, which has a value where the integrand has one. Over ℂ the points where
`f / g` is on the branch cut are left out; there `f / g` must not be constant, because a negative constant
is on the cut everywhere. -/

namespace OSR.Rubi.S9_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule21` over ℝ for both signs of `f / g`. -/
def rule21_both_signs : CRule := {rule21 with
  id := rule21.id ++ "_both_signs"
  result := .app1 .ln (.app1 .abs (.app2 .mul (.fn "f" (.args [.var "x"])) (.pow (.fn "g" (.args [.var "x"])) (.int (-1)))))}

noncomputable def rule21_both_signs.heads : List OSR.HeadSem := [OSR.Heads.derivative]

theorem rule21_both_signs_v2fractional_real :
    CRule.HoldsFX rule21_both_signs.heads rule21_both_signs .real :=
  ⟨by simp [Supported, rule21_both_signs.heads, Heads.derivative], fun E hE => by
    have rd := readsDerivative_real (by simp [rule21_both_signs.heads]) hE
    refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
    rw [rule21_both_signs, rule21] at hF ⊢
    read_rule at hF ⊢
    have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
    have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
    have h0 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).ext.fn "f" [v] ≠ 0 ∧ (Interp.real.withExt E).ext.fn "g" [v] ≠ 0 :=
      hF.mono fun v hv => by simpa using hv.2.2
    obtain ⟨f0, g0⟩ := h0.self_of_nhds
    refine ⟨_, _, (Real.hasDerivAt_log (mul_ne_zero f0 (inv_ne_zero g0))).comp t
      (k1.self_of_nhds.fun_mul (k2.self_of_nhds.fun_inv g0)), ?_, (hF.and h0).mono fun v hv => ?_⟩
    · field_simp
    · obtain ⟨f1, g1⟩ := hv.2
      rw [lnDefined_abs_real, ln_abs_real]
      exact ⟨⟨⟨by tauto, trivial⟩, mul_ne_zero f1 (inv_ne_zero g1)⟩, rfl⟩⟩

/-- `rule21` over ℂ, off the branch cut, where `f / g` is not constant. -/
def rule21_nonconstant : CRule := {rule21 with
  id := rule21.id ++ "_nonconstant"
  conditions := [.pred Heads.nonconstantSymbol "x"
    (.args [.app2 .mul (.fn "f" (.args [.var "x"])) (.pow (.fn "g" (.args [.var "x"])) (.int (-1)))]) (.args [])]
  offCutComplex := [.app2 .mul (.fn "f" (.args [.var "x"])) (.pow (.fn "g" (.args [.var "x"])) (.int (-1)))]}

noncomputable def rule21_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.nonconstant]

theorem rule21_nonconstant_v2fractional_complex :
    CRule.HoldsFX rule21_nonconstant.heads rule21_nonconstant .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule21_nonconstant, rule21])
    (by simp [Supported, rule21_nonconstant.heads, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => ?_) fun E hE env hcs t hF hC => ?_
  · have L := Laws.complexWith E
    have rd := readsDerivative_complex (by simp [rule21_nonconstant.heads]) hE
    have rn := readsNonconstant_complex (by simp [rule21_nonconstant.heads]) hE
    refine cutThin_of_varies fun env hc t hF e he => ?_
    replace hc := L.conds hc
    rw [rule21_nonconstant] at hc
    read_rule at hc
    obtain rfl := List.mem_singleton.1 he
    obtain hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    rw [rule21_nonconstant, rule21] at hF
    read_rule at hF
    have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
    have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
    have h0 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).ext.fn "f" [v] ≠ 0 ∧ (Interp.complex.withExt E).ext.fn "g" [v] ≠ 0 :=
      hF.mono fun v hv => by simpa using hv.2.2
    refine ⟨hF.and h0 |>.mono fun v hv => (L.read _ _).2.2 ?_, (Varies.of_nonconstant (u := fun v =>
      (Interp.complex.withExt E).ext.fn "f" [v] * ((Interp.complex.withExt E).ext.fn "g" [v])⁻¹) ?_ ?_).congr fun v => ?_⟩
    · obtain ⟨hv, f1, g1⟩ := hv
      read_rule
      tauto
    · filter_upwards [k1, k2, h0] with v d1 d2 h0
      exact (d1.fun_mul (d2.fun_inv h0.2)).differentiableAt
    · simp only [toInt?_neg_one] at hc
      simpa using (rn _).1 hc.2 t ((hF.and h0).mono fun v hv => by
        obtain ⟨hv, f1, g1⟩ := hv
        simp
        tauto)
    · rw [(L.read _ _).1]
      read_rule
      try rfl
  · have L := Laws.complexWith E
    have rd := readsDerivative_complex (by simp [rule21_nonconstant.heads]) hE
    obtain hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    rw [rule21_nonconstant, rule21] at hF
    read_rule at hF
    have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
    have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
    have h0 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).ext.fn "f" [v] ≠ 0 ∧ (Interp.complex.withExt E).ext.fn "g" [v] ≠ 0 :=
      hF.mono fun v hv => by simpa using hv.2.2
    replace hC := hC.mono fun v hv => (L.read _ _).1 ▸ hv _ (List.mem_singleton.2 rfl)
    read_rule at hC
    obtain ⟨f0, g0⟩ := h0.self_of_nhds
    refine L.antideriv_at ((Complex.hasDerivAt_log hC.self_of_nhds).comp t
      (k1.self_of_nhds.fun_mul (k2.self_of_nhds.fun_inv g0))) ?_ ((hF.and (h0.and hC)).mono fun v hv => ?_)
    · rw [rule21_nonconstant, rule21]
      read_rule
      field_simp
    · obtain ⟨hv, ⟨f1, g1⟩, hs⟩ := hv
      rw [rule21_nonconstant, rule21]
      read_rule
      exact ⟨⟨by tauto, mul_ne_zero f1 (inv_ne_zero g1)⟩, rfl⟩

end

end OSR.Rubi.S9_1
