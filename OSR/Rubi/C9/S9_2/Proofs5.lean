module

public import OSR.Rubi.C9.S9_2.Stated
public import OSR.Toolkit.PiecewiseLinearIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: powers of two piecewise linear functions

`b u - a v` is constant on every interval for piecewise linear functions `u` and `v` with the derivatives `a`
and `b`. -/

namespace OSR.Rubi.S9_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_near (L : Laws I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.rec_near fun env hc t hF => ?_
  rw [rule2] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  obtain ⟨d2, -⟩ := hv.self_of_nhds
  have u0 : I.ext.fn "u" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  refine ⟨fun y => b * y * a⁻¹, _, -1 * ((b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * a⁻¹), ((hasDerivAt_id' t).const_mul b).mul_const _, ?_, ?_⟩
  · field_simp
    ring
  · filter_upwards [hF, hu, hv, PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)] with y hw hy hz hK 
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    simp only [e1, e2, hK]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule2_near (.realWith E) (readsDerivative_real (by simp [rule2.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule2.heads]) _ rfl)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule2_near (.complexWith E) (readsDerivative_complex (by simp [rule2.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule2.heads]) _ rfl)⟩

theorem rule3_near (L : Laws I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.rec_near fun env hc t hF => ?_
  rw [rule3] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "n" ≠ 0 := by
    have : ¬env "n" = 0 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  obtain ⟨d2, -⟩ := hv.self_of_nhds
  have u0 : I.ext.fn "u" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => P.pow (I.ext.fn "v" [y]) (env "n") * (a * env "n")⁻¹, _, -1 * ((b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * a⁻¹), (L.deriv_pow d2 (.inr pv.self_of_nhds)).mul_const _, ?_, ?_⟩
  · have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e3, v4]
    field_simp
    ring
  · filter_upwards [hF, hu, hv, PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pv] with y hw hy hz hK qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    simp only [e1, e2, hK, e3]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule3_near (.realWith E) (readsDerivative_real (by simp [rule3.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule3.heads]) _ rfl)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule3_near (.complexWith E) (readsDerivative_complex (by simp [rule3.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule3.heads]) _ rfl)⟩

theorem rule4_near (L : Laws I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.rec_near₂ fun env hc t hF => ?_
  rw [rule4] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or] at hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have u0 : I.ext.fn "u" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  have v0 : I.ext.fn "v" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  refine ⟨fun y => 0, _, b * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹, -1 * (a * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹), hasDerivAt_const t 0, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    field_simp
    linear_combination hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)] with y hw hy hz hK 
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    simp only [e1, e2, hK]
    exact ⟨by tauto, by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule4_near (.realWith E) (readsDerivative_real (by simp [rule4.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule4.heads]) _ rfl)
      (readsApart_real (by simp [rule4.heads]) hE)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule4_near (.complexWith E) (readsDerivative_complex (by simp [rule4.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule4.heads]) _ rfl)
      (readsApart_complex (by simp [rule4.heads]) hE)⟩

theorem rule7_near (L : Laws I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.rec_near fun env hc t hF => ?_
  rw [rule7] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "n" + 1 ≠ 0 := by
    have : ¬env "n" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have u0 : I.ext.fn "u" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => P.pow (I.ext.fn "v" [y]) (env "n" + 1) * ((env "n" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, _, -1 * (a * (env "n" + 1) * ((env "n" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹), (L.deriv_pow d2 (.inr v1)).mul_const _, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    rw [show env "n" + 1 + -1 = env "n" by ring, v3]
    field_simp
    linear_combination P.pow (I.ext.fn "v" [t]) (env "n") * hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pv] with y hw hy hz hK qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    simp only [e1, e2, hK]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule7_near (.realWith E) (readsDerivative_real (by simp [rule7.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule7.heads]) _ rfl)
      (readsApart_real (by simp [rule7.heads]) hE)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule7_near (.complexWith E) (readsDerivative_complex (by simp [rule7.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule7.heads]) _ rfl)
      (readsApart_complex (by simp [rule7.heads]) hE)⟩

theorem rule11_near (L : Laws I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I) :
    AntiderivHoldsUnderF I P "x" rule11.conditions rule11.body rule11.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  rw [rule11] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "m" + 1 ≠ 0 := by
    have : ¬env "m" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  have hmn : env "m" + env "n" + 2 = 0 := by tauto
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => -1 * (P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n" + 1)) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, _, (((L.deriv_pow d1 (.inr u1)).fun_mul (L.deriv_pow d2 (.inr v1))).const_mul (-1)).mul_const _, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    rw [show env "m" + 1 + -1 = env "m" by ring, show env "n" + 1 + -1 = env "n" by ring, u3, v3, show env "n" = -2 - env "m" by linear_combination hmn]
    field_simp
    linear_combination P.pow (I.ext.fn "u" [t]) (env "m") * P.pow (I.ext.fn "v" [t]) (-2 - env "m") * (env "m" + 1) * hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pu, pv] with y hw hy hz hK qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    simp only [e1, e2, hK]
    exact ⟨by tauto, by ring⟩

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule11_near (.realWith E) (readsDerivative_real (by simp [rule11.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule11.heads]) _ rfl)
      (readsApart_real (by simp [rule11.heads]) hE)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule11_near (.complexWith E) (readsDerivative_complex (by simp [rule11.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule11.heads]) _ rfl)
      (readsApart_complex (by simp [rule11.heads]) hE)⟩

theorem rule15_near (L : Laws I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.rec_near fun env hc t hF => ?_
  rw [rule15] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "m" + 1 ≠ 0 := by
    have : ¬env "m" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => -1 * (P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n" + 1)) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, _, b * (env "m" + env "n" + 2) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, (((L.deriv_pow d1 (.inr u1)).fun_mul (L.deriv_pow d2 (.inr v1))).const_mul (-1)).mul_const _, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    rw [show env "m" + 1 + -1 = env "m" by ring, show env "n" + 1 + -1 = env "n" by ring, u3, v3]
    field_simp
    linear_combination P.pow (I.ext.fn "u" [t]) (env "m") * P.pow (I.ext.fn "v" [t]) (env "n") * (env "m" + 1) * hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pu, pv] with y hw hy hz hK qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    simp only [e1, e2, hK]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule15_near (.realWith E) (readsDerivative_real (by simp [rule15.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule15.heads]) _ rfl)
      (readsApart_real (by simp [rule15.heads]) hE)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule15_near (.complexWith E) (readsDerivative_complex (by simp [rule15.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule15.heads]) _ rfl)
      (readsApart_complex (by simp [rule15.heads]) hE)⟩

theorem rule16_near (L : Laws I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.rec_near fun env hc t hF => ?_
  rw [rule16] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "m" + 1 ≠ 0 := by
    have : ¬env "m" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => -1 * (P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n" + 1)) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, _, b * (env "m" + env "n" + 2) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, (((L.deriv_pow d1 (.inr u1)).fun_mul (L.deriv_pow d2 (.inr v1))).const_mul (-1)).mul_const _, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    rw [show env "m" + 1 + -1 = env "m" by ring, show env "n" + 1 + -1 = env "n" by ring, u3, v3]
    field_simp
    linear_combination P.pow (I.ext.fn "u" [t]) (env "m") * P.pow (I.ext.fn "v" [t]) (env "n") * (env "m" + 1) * hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pu, pv] with y hw hy hz hK qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    simp only [e1, e2, hK]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule16_near (.realWith E) (readsDerivative_real (by simp [rule16.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule16.heads]) _ rfl)
      (readsApart_real (by simp [rule16.heads]) hE)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads, Heads.derivative, Heads.piecewiseLinear, Heads.apart], fun E hE =>
    rule16_near (.complexWith E) (readsDerivative_complex (by simp [rule16.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule16.heads]) _ rfl)
      (readsApart_complex (by simp [rule16.heads]) hE)⟩

theorem rule14_near (L : Laws I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.rec_near fun env hc t hF => ?_
  rw [rule14] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "m" + env "n" + 1 ≠ 0 := by
    have : ¬env "m" + env "n" + 1 = 0 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  obtain ⟨d2, -⟩ := hv.self_of_nhds
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n") * (a * (env "m" + env "n" + 1))⁻¹, _, -1 * (env "n" * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * (a * (env "m" + env "n" + 1))⁻¹), ((L.deriv_pow d1 (.inr u1)).fun_mul (L.deriv_pow d2 (.inr pv.self_of_nhds))).mul_const _, ?_, ?_⟩
  · have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e3, show env "m" + 1 + -1 = env "m" by ring, u3, v4]
    field_simp
    ring
  · filter_upwards [hF, hu, hv, PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pu, pv] with y hw hy hz hK qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    simp only [e1, e2, hK, e3]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule14_near (.realWith E) (readsDerivative_real (by simp [rule14.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule14.heads]) _ rfl)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule14_near (.complexWith E) (readsDerivative_complex (by simp [rule14.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule14.heads]) _ rfl)⟩

theorem rule1_near (L : Laws I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals rule1.substs := by
  refine L.subst_near fun env hc t hF => ?_
  rw [rule1] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  refine ⟨fun y => I.ext.fn "u" [y], a, a⁻¹, hu.self_of_nhds.1, hF.mono fun y hy => hy.1, fun y => rfl,
    (L.pow.defined_nhds _ _ hF.self_of_nhds.2).mono fun w hw => hw, ?_, hu.mono fun y hy Φ => ?_⟩
  · field_simp
  · obtain ⟨-, e1, g1⟩ := hy
    simp only [e1]
    exact ⟨by tauto, by ring⟩

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule1_near (.realWith E) (readsDerivative_real (by simp [rule1.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule1.heads]) _ rfl)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rule1_near (.complexWith E) (readsDerivative_complex (by simp [rule1.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule1.heads]) _ rfl)⟩

end

end OSR.Rubi.S9_2
