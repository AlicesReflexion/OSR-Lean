module

public import OSR.Rubi.C9.S9_1.Stated
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 9.1: rules with the derivatives of unknown functions -/

namespace OSR.Rubi.S9_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_product (.realWith E)
      (readsDerivative_real (by simp [rule9.heads]) hE) (readsDefinedNear_real (by simp [rule9.heads]) hE)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_product (.complexWith E)
      (readsDerivative_complex (by simp [rule9.heads]) hE) (readsDefinedNear_complex (by simp [rule9.heads]) hE)⟩

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_product (.realWith E)
      (readsDerivative_real (by simp [rule12.heads]) hE) (readsOpenDomain_real (by simp [rule12.heads]) hE)
      (readsApart_real (by simp [rule12.heads]) hE) openMaps_real⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_product (.complexWith E)
      (readsDerivative_complex (by simp [rule12.heads]) hE) (readsOpenDomain_complex (by simp [rule12.heads]) hE)
      (readsApart_complex (by simp [rule12.heads]) hE) openMaps_complex⟩

theorem rule19_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivHoldsUnderF I P "x" rule19.conditions rule19.body rule19.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  rw [rule19] at hF ⊢
  read_rule at hF ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  exact ⟨_, _, k1.self_of_nhds.fun_mul k2.self_of_nhds, by read_rule, hF.mono fun v hv => by
    (try read_rule); tauto⟩

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads, Heads.derivative], fun E hE =>
    rule19_near (.realWith E)
      (readsDerivative_real (by simp [rule19.heads]) hE)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.derivative], fun E hE =>
    rule19_near (.complexWith E)
      (readsDerivative_complex (by simp [rule19.heads]) hE)⟩

theorem rule20_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivHoldsUnderF I P "x" rule20.conditions rule20.body rule20.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  rw [rule20] at hF ⊢
  read_rule at hF ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have h0 : I.ext.fn "g" [t] ≠ 0 := fun h => hF.self_of_nhds.2.2 (by rw [h]; ring)
  exact ⟨_, _, k1.self_of_nhds.fun_mul (k2.self_of_nhds.fun_inv h0), by (try read_rule); field_simp, hF.mono fun v hv => by
    have hg : I.ext.fn "g" [v] ≠ 0 := fun h => hv.2.2 (by rw [h]; ring)
    read_rule
    tauto⟩

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.derivative], fun E hE =>
    rule20_near (.realWith E)
      (readsDerivative_real (by simp [rule20.heads]) hE)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.derivative], fun E hE =>
    rule20_near (.complexWith E)
      (readsDerivative_complex (by simp [rule20.heads]) hE)⟩

end

end OSR.Rubi.S9_1
