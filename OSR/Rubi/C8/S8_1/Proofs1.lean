module

public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.BranchCuts
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C8.S8_1.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S8_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads, Heads.erf], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.erf], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.erfc], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.erfc], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.erfi], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.erfi], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads, Heads.erf], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads, Heads.erf], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads, Heads.erfc], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads, Heads.erfc], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.erfi], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.erfi], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_holdsF [CharZero 𝕜] {G Gc : 𝕜 → 𝕜} {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) (K : PowerCalc I P) (hG : IsErf I G)
    (hGc : IsErfc I Gc) (hsum : ∀ z, Gc z = 1 - G z)
    (hln : ∀ z, Off z → I.lnDefined z ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivRecHoldsF I P "x" rule11.conditions (cutAway rule11.body [.var "x"]) rule11.result
      rule11.integrals := by
  refine antiderivRecHoldsF_cutAway hP fun env hcs t hF => ?_
  have hx : ∀ᶠ v in 𝓝 t, Off v := hF.mono fun v hv => by
    simpa [evalF] using (hv.2 _ (List.mem_singleton.2 rfl)).2
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    have h := hv.1
    simp [rule11, DefinedF, DefinedArgsF, evalF, evalArgsF, hGc.dom, K.pow_neg_one] at h
    exact K.ne_of_closed_neg_one h
  refine ⟨?_, fun Φ hΦ => ⟨hx.mono fun v hv => ?_, ?_⟩⟩
  · simp only [rule11, List.mem_singleton, forall_eq]
    exact hx0.mono fun v hv => by
      simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hG.dom, hv]
  · simp [rule11, DefinedF, evalF, recEnv, (hln _ hv).1]
  · have h1 := hΦ _ (List.mem_singleton.2 rfl)
    refine (((hln _ hx.self_of_nhds).2.fun_add (h1.const_mul (-1))).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun v => ?_)
    · simp [rule11, evalF, evalArgsF, hG.head, hGc.head, hsum, K.pow_neg_one]
      ring
    · simp [rule11, evalF, recEnv]

theorem rule11_covers (E : Ext ℝ) (hE : E.Admits HeadSem.real rule11.heads) :
    CutCovers (Interp.real.withExt E) (PowerExt.realWith E) "x" rule11.conditions rule11.body
      [.var "x"] := by
  intro env _ _
  refine ⟨1, (lt_mem_nhds one_pos).mono fun v hv => (definedF_cutAway_real _ _).2 ⟨?_, ?_⟩⟩
  · simp [rule11, DefinedF, DefinedArgsF, evalF, evalArgsF,
      (IsErfc.real (by simp [rule11.heads]) hE).dom, (ne_of_gt hv : v ≠ 0)]
  · simpa [DefinedF, evalF] using hv

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.erf, Heads.erfc], fun E hE => ⟨rule11_covers E hE,
    rule11_holdsF half_real (PowerCalc.realWith E) (IsErf.real (by simp [rule11.heads]) hE)
      (IsErfc.real (by simp [rule11.heads]) hE) (fun _ => rfl)
      fun _ hz => ⟨hz, Real.hasDerivAt_log hz.ne'⟩⟩⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.erf, Heads.erfc], fun E hE =>
    ⟨cutThin_within (x := "x") (by decide) fun env _ t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact (Varies.var t).congr fun v => by simp [rule11, evalF],
    rule11_holdsF half_complex (PowerCalc.complexWith E)
      (IsErf.complex (by simp [rule11.heads]) hE) (IsErfc.complex (by simp [rule11.heads]) hE)
      (fun _ => rfl) fun _ hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩⟩⟩

end

end OSR.Rubi.S8_1
