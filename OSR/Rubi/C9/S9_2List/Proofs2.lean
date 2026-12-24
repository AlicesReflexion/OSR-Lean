module

public import OSR.Rubi.C9.S9_2List.Stated
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: rules with the derivatives of unknown functions -/

namespace OSR.Rubi.S9_2List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule1_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivHoldsUnderF I P "x" listRule1.conditions listRule1.body listRule1.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  rw [listRule1] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨hN, hg⟩ := (rd.dom _ _).1 hF.self_of_nhds.2
  exact ⟨_, _, (rd.at hN hg).2, rfl, hN.mono fun v hv => ⟨hv, rfl⟩⟩

theorem listRule1_v2fractional_real : CRule.HoldsFX listRule1.heads listRule1 .real :=
  ⟨by simp [Supported, listRule1.heads, Heads.derivative], fun E hE =>
    listRule1_near (.realWith E)
      (readsDerivative_real (by simp [listRule1.heads]) hE)⟩

theorem listRule1_v2fractional_complex : CRule.HoldsFX listRule1.heads listRule1 .complex :=
  ⟨by simp [Supported, listRule1.heads, Heads.derivative], fun E hE =>
    listRule1_near (.complexWith E)
      (readsDerivative_complex (by simp [listRule1.heads]) hE)⟩

theorem listRule4_near [CharZero 𝕜] (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivRecHoldsF I P "x" listRule4.conditions listRule4.body listRule4.result listRule4.integrals := by
  refine L.reduction_near (derivative% listRule4) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule4, List.cons_append, List.nil_append, Smooth, withHoles, Expr.varList] at hc hF hN ⊢
  read_rule at hc hF hN ⊢
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2
  obtain ⟨k1, k2⟩ := rd.at hN1 hg
  exact ⟨hN1.self_of_nhds, ⟨hN1.self_of_nhds, k2, hN1⟩, by ring⟩

theorem listRule4_v2fractional_real : CRule.HoldsFX listRule4.heads listRule4 .real :=
  ⟨by simp [Supported, listRule4.heads, Heads.derivative], fun E hE =>
    listRule4_near (.realWith E)
      (readsDerivative_real (by simp [listRule4.heads]) hE)⟩

theorem listRule4_v2fractional_complex : CRule.HoldsFX listRule4.heads listRule4 .complex :=
  ⟨by simp [Supported, listRule4.heads, Heads.derivative], fun E hE =>
    listRule4_near (.complexWith E)
      (readsDerivative_complex (by simp [listRule4.heads]) hE)⟩

theorem listRule5_near [CharZero 𝕜] (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivRecHoldsF I P "x" listRule5.conditions listRule5.body listRule5.result listRule5.integrals := by
  refine L.reduction_near (derivative% listRule5) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule5, List.cons_append, List.nil_append, Smooth, withHoles, Expr.varList] at hc hF hN ⊢
  read_rule at hc hF hN ⊢
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2
  obtain ⟨k1, k2⟩ := rd.at hN1 hg
  exact ⟨hN1.self_of_nhds, ⟨hN1.self_of_nhds, k2, hN1⟩, by ring⟩

theorem listRule5_v2fractional_real : CRule.HoldsFX listRule5.heads listRule5 .real :=
  ⟨by simp [Supported, listRule5.heads, Heads.derivative], fun E hE =>
    listRule5_near (.realWith E)
      (readsDerivative_real (by simp [listRule5.heads]) hE)⟩

theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  ⟨by simp [Supported, listRule5.heads, Heads.derivative], fun E hE =>
    listRule5_near (.complexWith E)
      (readsDerivative_complex (by simp [listRule5.heads]) hE)⟩

theorem listRule8_v2fractional_real : CRule.HoldsFX listRule8.heads listRule8 .real :=
  ⟨by simp [Supported, listRule8.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_function (.realWith E)
      (readsDerivative_real (by simp [listRule8.heads]) hE) (readsDefinedNear_real (by simp [listRule8.heads]) hE)⟩

theorem listRule8_v2fractional_complex : CRule.HoldsFX listRule8.heads listRule8 .complex :=
  ⟨by simp [Supported, listRule8.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_function (.complexWith E)
      (readsDerivative_complex (by simp [listRule8.heads]) hE) (readsDefinedNear_complex (by simp [listRule8.heads]) hE)⟩

theorem listRule9_v2fractional_real : CRule.HoldsFX listRule9.heads listRule9 .real :=
  ⟨by simp [Supported, listRule9.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_product (.realWith E)
      (readsDerivative_real (by simp [listRule9.heads]) hE) (readsDefinedNear_real (by simp [listRule9.heads]) hE)⟩

theorem listRule9_v2fractional_complex : CRule.HoldsFX listRule9.heads listRule9 .complex :=
  ⟨by simp [Supported, listRule9.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_product (.complexWith E)
      (readsDerivative_complex (by simp [listRule9.heads]) hE) (readsDefinedNear_complex (by simp [listRule9.heads]) hE)⟩

theorem listRule10_v2fractional_real : CRule.HoldsFX listRule10.heads listRule10 .real :=
  ⟨by simp [Supported, listRule10.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_product (.realWith E)
      (readsDerivative_real (by simp [listRule10.heads]) hE) (readsDefinedNear_real (by simp [listRule10.heads]) hE)⟩

theorem listRule10_v2fractional_complex : CRule.HoldsFX listRule10.heads listRule10 .complex :=
  ⟨by simp [Supported, listRule10.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_product (.complexWith E)
      (readsDerivative_complex (by simp [listRule10.heads]) hE) (readsDefinedNear_complex (by simp [listRule10.heads]) hE)⟩

theorem listRule11_v2fractional_real : CRule.HoldsFX listRule11.heads listRule11 .real :=
  ⟨by simp [Supported, listRule11.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_product (.realWith E)
      (readsDerivative_real (by simp [listRule11.heads]) hE) (readsDefinedNear_real (by simp [listRule11.heads]) hE)⟩

theorem listRule11_v2fractional_complex : CRule.HoldsFX listRule11.heads listRule11 .complex :=
  ⟨by simp [Supported, listRule11.heads, Heads.derivative, Heads.definedNear], fun E hE =>
    Laws.subst_product (.complexWith E)
      (readsDerivative_complex (by simp [listRule11.heads]) hE) (readsDefinedNear_complex (by simp [listRule11.heads]) hE)⟩

theorem listRule12_v2fractional_real : CRule.HoldsFX listRule12.heads listRule12 .real :=
  ⟨by simp [Supported, listRule12.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_product (.realWith E)
      (readsDerivative_real (by simp [listRule12.heads]) hE) (readsOpenDomain_real (by simp [listRule12.heads]) hE)
      (readsApart_real (by simp [listRule12.heads]) hE) openMaps_real⟩

theorem listRule12_v2fractional_complex : CRule.HoldsFX listRule12.heads listRule12 .complex :=
  ⟨by simp [Supported, listRule12.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_product (.complexWith E)
      (readsDerivative_complex (by simp [listRule12.heads]) hE) (readsOpenDomain_complex (by simp [listRule12.heads]) hE)
      (readsApart_complex (by simp [listRule12.heads]) hE) openMaps_complex⟩

theorem listRule13_v2fractional_real : CRule.HoldsFX listRule13.heads listRule13 .real :=
  ⟨by simp [Supported, listRule13.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_product (.realWith E)
      (readsDerivative_real (by simp [listRule13.heads]) hE) (readsOpenDomain_real (by simp [listRule13.heads]) hE)
      (readsApart_real (by simp [listRule13.heads]) hE) openMaps_real⟩

theorem listRule13_v2fractional_complex : CRule.HoldsFX listRule13.heads listRule13 .complex :=
  ⟨by simp [Supported, listRule13.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_product (.complexWith E)
      (readsDerivative_complex (by simp [listRule13.heads]) hE) (readsOpenDomain_complex (by simp [listRule13.heads]) hE)
      (readsApart_complex (by simp [listRule13.heads]) hE) openMaps_complex⟩

theorem listRule15_v2fractional_real : CRule.HoldsFX listRule15.heads listRule15 .real :=
  ⟨by simp [Supported, listRule15.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_product (.realWith E)
      (readsDerivative_real (by simp [listRule15.heads]) hE) (readsOpenDomain_real (by simp [listRule15.heads]) hE)
      (readsApart_real (by simp [listRule15.heads]) hE) openMaps_real⟩

theorem listRule15_v2fractional_complex : CRule.HoldsFX listRule15.heads listRule15 .complex :=
  ⟨by simp [Supported, listRule15.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_product (.complexWith E)
      (readsDerivative_complex (by simp [listRule15.heads]) hE) (readsOpenDomain_complex (by simp [listRule15.heads]) hE)
      (readsApart_complex (by simp [listRule15.heads]) hE) openMaps_complex⟩

theorem listRule14_v2fractional_real : CRule.HoldsFX listRule14.heads listRule14 .real :=
  ⟨by simp [Supported, listRule14.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_product_power (.realWith E)
      (readsDerivative_real (by simp [listRule14.heads]) hE) (readsOpenDomain_real (by simp [listRule14.heads]) hE)
      (readsApart_real (by simp [listRule14.heads]) hE) openMaps_real⟩

theorem listRule14_v2fractional_complex : CRule.HoldsFX listRule14.heads listRule14 .complex :=
  ⟨by simp [Supported, listRule14.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_product_power (.complexWith E)
      (readsDerivative_complex (by simp [listRule14.heads]) hE) (readsOpenDomain_complex (by simp [listRule14.heads]) hE)
      (readsApart_complex (by simp [listRule14.heads]) hE) openMaps_complex⟩

theorem listRule16_v2fractional_real : CRule.HoldsFX listRule16.heads listRule16 .real :=
  ⟨by simp [Supported, listRule16.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_power (.realWith E)
      (readsDerivative_real (by simp [listRule16.heads]) hE) (readsOpenDomain_real (by simp [listRule16.heads]) hE)
      (readsApart_real (by simp [listRule16.heads]) hE) openMaps_real⟩

theorem listRule16_v2fractional_complex : CRule.HoldsFX listRule16.heads listRule16 .complex :=
  ⟨by simp [Supported, listRule16.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_power (.complexWith E)
      (readsDerivative_complex (by simp [listRule16.heads]) hE) (readsOpenDomain_complex (by simp [listRule16.heads]) hE)
      (readsApart_complex (by simp [listRule16.heads]) hE) openMaps_complex⟩

theorem listRule17_v2fractional_real : CRule.HoldsFX listRule17.heads listRule17 .real :=
  ⟨by simp [Supported, listRule17.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_power (.realWith E)
      (readsDerivative_real (by simp [listRule17.heads]) hE) (readsOpenDomain_real (by simp [listRule17.heads]) hE)
      (readsApart_real (by simp [listRule17.heads]) hE) openMaps_real⟩

theorem listRule17_v2fractional_complex : CRule.HoldsFX listRule17.heads listRule17 .complex :=
  ⟨by simp [Supported, listRule17.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_power (.complexWith E)
      (readsDerivative_complex (by simp [listRule17.heads]) hE) (readsOpenDomain_complex (by simp [listRule17.heads]) hE)
      (readsApart_complex (by simp [listRule17.heads]) hE) openMaps_complex⟩

theorem listRule18_v2fractional_real : CRule.HoldsFX listRule18.heads listRule18 .real :=
  ⟨by simp [Supported, listRule18.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_power (.realWith E)
      (readsDerivative_real (by simp [listRule18.heads]) hE) (readsOpenDomain_real (by simp [listRule18.heads]) hE)
      (readsApart_real (by simp [listRule18.heads]) hE) openMaps_real⟩

theorem listRule18_v2fractional_complex : CRule.HoldsFX listRule18.heads listRule18 .complex :=
  ⟨by simp [Supported, listRule18.heads, Heads.derivative, Heads.apart, Heads.openDomain], fun E hE =>
    Laws.subst_power_power (.complexWith E)
      (readsDerivative_complex (by simp [listRule18.heads]) hE) (readsOpenDomain_complex (by simp [listRule18.heads]) hE)
      (readsApart_complex (by simp [listRule18.heads]) hE) openMaps_complex⟩

end

end OSR.Rubi.S9_2List
