module

public import OSR.Rubi.C9.S9_3.Stated4
public import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: substitutions for an unknown function in powers -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals rule13.substs := by
  refine L.subst_open rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule13] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule13]
    read_powers

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads, Heads.derivative], fun E hE =>
    rule13_near (.realWith E) (readsDerivative_real (by simp [rule13.heads]) hE)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.derivative], fun E hE =>
    rule13_near (.complexWith E) (readsDerivative_complex (by simp [rule13.heads]) hE)⟩

theorem rule14_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals rule14.substs := by
  refine L.subst_open rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule14] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule14]
    read_powers

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.derivative], fun E hE =>
    rule14_near (.realWith E) (readsDerivative_real (by simp [rule14.heads]) hE)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads, Heads.derivative], fun E hE =>
    rule14_near (.complexWith E) (readsDerivative_complex (by simp [rule14.heads]) hE)⟩

theorem rule15_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals rule15.substs := by
  refine L.subst_open rd (fun env => env "q1") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule15] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule15]
    read_powers

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads, Heads.derivative], fun E hE =>
    rule15_near (.realWith E) (readsDerivative_real (by simp [rule15.heads]) hE)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.derivative], fun E hE =>
    rule15_near (.complexWith E) (readsDerivative_complex (by simp [rule15.heads]) hE)⟩

theorem rule17_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals rule17.substs := by
  refine L.subst_open rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule17] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule17]
    read_powers

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads, Heads.derivative], fun E hE =>
    rule17_near (.realWith E) (readsDerivative_real (by simp [rule17.heads]) hE)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.derivative], fun E hE =>
    rule17_near (.complexWith E) (readsDerivative_complex (by simp [rule17.heads]) hE)⟩

theorem rule18_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals rule18.substs := by
  refine L.subst_open rd (fun env => env "q" * env "r") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule18] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule18]
    read_powers

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads, Heads.derivative], fun E hE =>
    rule18_near (.realWith E) (readsDerivative_real (by simp [rule18.heads]) hE)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads, Heads.derivative], fun E hE =>
    rule18_near (.complexWith E) (readsDerivative_complex (by simp [rule18.heads]) hE)⟩

theorem rule19_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals rule19.substs := by
  refine L.subst_open rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule19] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule19]
    read_powers

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads, Heads.derivative], fun E hE =>
    rule19_near (.realWith E) (readsDerivative_real (by simp [rule19.heads]) hE)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.derivative], fun E hE =>
    rule19_near (.complexWith E) (readsDerivative_complex (by simp [rule19.heads]) hE)⟩

theorem rule20_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs := by
  refine L.subst_open rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule20] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule20]
    read_powers

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.derivative], fun E hE =>
    rule20_near (.realWith E) (readsDerivative_real (by simp [rule20.heads]) hE)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.derivative], fun E hE =>
    rule20_near (.complexWith E) (readsDerivative_complex (by simp [rule20.heads]) hE)⟩

theorem rule21_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals rule21.substs := by
  refine L.subst_open rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule21] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule21]
    read_powers

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.derivative], fun E hE =>
    rule21_near (.realWith E) (readsDerivative_real (by simp [rule21.heads]) hE)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.derivative], fun E hE =>
    rule21_near (.complexWith E) (readsDerivative_complex (by simp [rule21.heads]) hE)⟩

theorem rule22_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals rule22.substs := by
  refine L.subst_open rd (fun env => env "q" * env "r") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule22] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule22]
    read_powers

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads, Heads.derivative], fun E hE =>
    rule22_near (.realWith E) (readsDerivative_real (by simp [rule22.heads]) hE)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads, Heads.derivative], fun E hE =>
    rule22_near (.complexWith E) (readsDerivative_complex (by simp [rule22.heads]) hE)⟩

theorem rule23_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals rule23.substs := by
  refine L.subst_open rd (fun env => env "q" * env "r") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule23] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule23]
    read_powers

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads, Heads.derivative], fun E hE =>
    rule23_near (.realWith E) (readsDerivative_real (by simp [rule23.heads]) hE)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads, Heads.derivative], fun E hE =>
    rule23_near (.complexWith E) (readsDerivative_complex (by simp [rule23.heads]) hE)⟩

theorem rule24_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals rule24.substs := by
  refine L.subst_open rd (fun env => env "q" * env "r") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule24] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule24]
    read_powers

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.derivative], fun E hE =>
    rule24_near (.realWith E) (readsDerivative_real (by simp [rule24.heads]) hE)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.derivative], fun E hE =>
    rule24_near (.complexWith E) (readsDerivative_complex (by simp [rule24.heads]) hE)⟩

theorem rule25_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals rule25.substs := by
  refine L.subst_open rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule25] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule25]
    read_powers

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads, Heads.derivative], fun E hE =>
    rule25_near (.realWith E) (readsDerivative_real (by simp [rule25.heads]) hE)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.derivative], fun E hE =>
    rule25_near (.complexWith E) (readsDerivative_complex (by simp [rule25.heads]) hE)⟩

theorem rule26_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals rule26.substs := by
  refine L.subst_open rd (fun env => env "q1") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rule26] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rule26]
    read_powers

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads, Heads.derivative], fun E hE =>
    rule26_near (.realWith E) (readsDerivative_real (by simp [rule26.heads]) hE)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads, Heads.derivative], fun E hE =>
    rule26_near (.complexWith E) (readsDerivative_complex (by simp [rule26.heads]) hE)⟩

end

end OSR.Rubi.S9_3
