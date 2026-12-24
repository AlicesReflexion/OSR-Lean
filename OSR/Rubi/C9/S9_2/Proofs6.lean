module

public import OSR.Rubi.C9.S9_2.Stated
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.PiecewiseLinearIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: `ln(a + b x)` and a power of a piecewise linear function -/

namespace OSR.Rubi.S9_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule18_near (L : Laws I P) (G : FractionalPower.LogCalc I) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.rec_near₂ fun env hc t hF => ?_
  rw [rule18] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  have hb : env "b" ≠ 0 := by tauto
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have hl : I.lnDefined (env "a" + env "b" * t) := by have := hF.self_of_nhds; tauto
  have l0 := G.ln_ne _ hl
  have dl : HasDerivAt (fun y => env "a" + env "b" * y) (env "b" * 1) t :=
    ((hasDerivAt_id' t).const_mul _).const_add _
  refine ⟨fun y => P.pow (I.ext.fn "u" [y]) (env "n") * (env "a" + env "b" * y) * I.ln (env "a" + env "b" * y) * (env "b")⁻¹, _, -1,
    -1 * (a * env "n" * (env "b")⁻¹), (((L.deriv_pow d1 (.inr pu.self_of_nhds)).fun_mul dl).fun_mul
      ((G.ln _ hl).comp t dl)).mul_const _, ?_, ?_⟩
  · have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e3, u4]
    simp only [Function.comp_apply]
    field_simp
    ring
  · filter_upwards [hF, hu, pu] with y hw hy qu
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    simp only [e1, e3]
    exact ⟨by tauto, by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule18_near (.realWith E) (LogCalc.realWith E) (readsDerivative_real (by simp [rule18.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule18.heads]) _ rfl)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule18.heads, Heads.derivative, Heads.piecewiseLinear])
    (fun E hE => cutThin_within (by decide) fun env hc t hw e he => by
      have hb : env "b" ≠ 0 := by
        have := (Laws.complexWith E).conds hc
        rw [rule18] at this
        read_rule at this
        tauto
      obtain rfl := List.mem_singleton.1 he
      refine (((Varies.var t).const_mul hb).const_add (env "a")).congr fun v => ?_
      rw [((Laws.complexWith E).read _ _).1]
      read_rule
      simp [rule18])
    fun E hE => rule18_near (.offLog E) (LogCalc.offLog E) (readsDerivative_complex (by simp [rule18.heads]) hE).offLog
      (hE Heads.piecewiseLinear (by simp [rule18.heads]) _ rfl)

theorem rule20_near (L : Laws I P) (G : FractionalPower.LogCalc I) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.rec_near₂ fun env hc t hF => ?_
  rw [rule20] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  have hb : env "b" ≠ 0 := by tauto
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have hl : I.lnDefined (env "a" + env "b" * t) := by have := hF.self_of_nhds; tauto
  have l0 := G.ln_ne _ hl
  have dl : HasDerivAt (fun y => env "a" + env "b" * y) (env "b" * 1) t :=
    ((hasDerivAt_id' t).const_mul _).const_add _
  have hm : env "m" + 1 ≠ 0 := by
    have : ¬env "m" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  have hd : env "b" * (env "m" + 1) ≠ 0 := mul_ne_zero hb hm
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (env "a" + env "b" * y) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => P.pow (I.ext.fn "u" [y]) (env "n") * P.pow (env "a" + env "b" * y) (env "m" + 1) * I.ln (env "a" + env "b" * y) * (env "b" * (env "m" + 1))⁻¹, _,
    -1 * (env "m" + 1)⁻¹, -1 * (a * env "n" * (env "b" * (env "m" + 1))⁻¹),
    (((L.deriv_pow d1 (.inr pu.self_of_nhds)).fun_mul (L.deriv_pow dl (.inr v1))).fun_mul
      ((G.ln _ hl).comp t dl)).mul_const _, ?_, ?_⟩
  · have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e3, u4, show env "m" + 1 + -1 = env "m" by ring, v3]
    simp only [Function.comp_apply]
    field_simp
    ring
  · filter_upwards [hF, hu, pu, pv] with y hw hy qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    simp only [e1, e3]
    exact ⟨by tauto, by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule20_near (.realWith E) (LogCalc.realWith E) (readsDerivative_real (by simp [rule20.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule20.heads]) _ rfl)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule20.heads, Heads.derivative, Heads.piecewiseLinear])
    (fun E hE => cutThin_within (by decide) fun env hc t hw e he => by
      have hb : env "b" ≠ 0 := by
        have := (Laws.complexWith E).conds hc
        rw [rule20] at this
        read_rule at this
        tauto
      obtain rfl := List.mem_singleton.1 he
      refine (((Varies.var t).const_mul hb).const_add (env "a")).congr fun v => ?_
      rw [((Laws.complexWith E).read _ _).1]
      read_rule
      simp [rule20])
    fun E hE => rule20_near (.offLog E) (LogCalc.offLog E) (readsDerivative_complex (by simp [rule20.heads]) hE).offLog
      (hE Heads.piecewiseLinear (by simp [rule20.heads]) _ rfl)

end

end OSR.Rubi.S9_2
