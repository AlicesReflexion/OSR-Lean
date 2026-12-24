module

public import OSR.Rubi.C9.S9_3.Stated4
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `F^v(x)` for an unknown function `v`, and a sum with an unknown factor -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_near (L : Laws I P) (B : ExpBase I P) (rd : ReadsDerivative I) :
    AntiderivHoldsUnderF I P "x" rule27.conditions rule27.body rule27.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  rw [rule27] at hc hF ⊢
  read_powers at hc hF ⊢
  have k := (rd.near (f := "v") (hF.mono fun v hv => ⟨hv.2.1, hv.1.2⟩)).self_of_nhds
  have l0 := B.ln_ne _ (by tauto) (by tauto : env "F" ≠ 1)
  refine ⟨_, _, (((B.deriv_pow L.fn k (hF.mono fun v hv => hv.2.2)).const_mul (env "q")).mul_const (I.ln (env "F"))⁻¹), ?_,
    hF.mono fun v hv => ⟨by tauto, rfl⟩⟩
  · field_simp

/-- Where the square root of `F ≠ 0` has a value, every power of `F` has one. -/
def RootBase (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ F : 𝕜, I.rootDefined F 2 → F ≠ 0 → ∀ p, P.powDefined F p

theorem rootBase_real (E : Ext ℝ) : RootBase (Interp.real.withExt E) (PowerExt.realWith E) := by
  intro F h h0 p
  refine .inl (lt_of_le_of_ne ?_ (Ne.symm h0))
  exact h.2

theorem rootBase_complex (E : Ext ℂ) : RootBase (Interp.complex.withExt E) (PowerExt.complexWith E) := by
  intro F h h0 p
  refine .inl ?_
  exact h.2.resolve_right h0

theorem rule28_near (L : Laws I P) (B : RootBase I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals rule28.substs := by
  refine L.subst_near fun env hc t h => ?_
  rw [rule28] at hc h ⊢
  read_powers at hc h ⊢
  have k := (rd.near (f := "v") (h.mono fun v hv => ⟨hv.2.1, hv.1.1.2⟩)).self_of_nhds
  have h0 := h.self_of_nhds
  have hB := B _ hc.2 (L.pow.ne_zero _ _ h0.2.2)
  refine ⟨fun v => I.ext.fn "v" [v], _, env "q", k, h.mono fun v hv => hv.2.1, fun _ => rfl,
    (L.pow_near continuousAt_id h0.1.2.2).mono fun w hw => ⟨hw, hB _⟩, by ring, .of_forall fun v Φ => ?_⟩
  read_powers

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads, Heads.derivative], fun E hE =>
    rule27_near (.realWith E) (.real E) (readsDerivative_real (by simp [rule27.heads]) hE)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads, Heads.derivative], fun E hE =>
    rule27_near (.complexWith E) (.complex E) (readsDerivative_complex (by simp [rule27.heads]) hE)⟩

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads, Heads.derivative], fun E hE =>
    rule28_near (.realWith E) (rootBase_real E) (readsDerivative_real (by simp [rule28.heads]) hE)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads, Heads.derivative], fun E hE =>
    rule28_near (.complexWith E) (rootBase_complex E) (readsDerivative_complex (by simp [rule28.heads]) hE)⟩

/-- `a I1 + b q (∫ x^n dx)[x = y]`: the first integral stays an integral over `x`. -/
theorem rule16_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals rule16.substs := by
  refine L.subst_second (by decide) fun env hc t h => ?_
  rw [rule16] at h ⊢
  read_powers at h ⊢
  have k := rd.near (f := "y") (h.mono fun v hv => ⟨hv.2.1, hv.1.2⟩)
  have h0 := h.self_of_nhds
  refine ⟨fun v => I.ext.fn "y" [v], _, env "a", env "b" * env "q", k.self_of_nhds, h.mono fun v hv => hv.2.1,
    fun _ => rfl, h.mono fun v hv => hv.1, L.pow_near continuousAt_id h0.2.2, by ring, .of_forall fun v z₁ z₂ => ?_⟩
  read_powers

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads, Heads.derivative], fun E hE =>
    rule16_near (.realWith E) (readsDerivative_real (by simp [rule16.heads]) hE)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads, Heads.derivative], fun E hE =>
    rule16_near (.complexWith E) (readsDerivative_complex (by simp [rule16.heads]) hE)⟩

end

end OSR.Rubi.S9_3
