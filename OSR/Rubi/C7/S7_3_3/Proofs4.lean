module

public import OSR.Rubi.C7.S7_3_3.Proofs3
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# RUBI 7.3.1 #13 and #15 off the cut of their second logarithm

The integrand has no logarithm.  The rules hold where `2 c (d + e x)/((c d + e)(1 + c x))` is off
the
branch cut.
-/

namespace OSR.Rubi.S7_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The argument of the second logarithm. -/
def shiftedArg (c d e x : 𝕜) : 𝕜 := 2 * c * (d + e * x) * ((c * d + e) * (1 + c * x))⁻¹

theorem shifted_denominators {c d e : 𝕜} (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0) :
    c * d + e ≠ 0 ∧ c * d - e ≠ 0 :=
  ⟨fun h' => h (by linear_combination (c * d - e) * h'),
    fun h' => h (by linear_combination (c * d + e) * h')⟩

theorem shiftedAt_real (E : Ext ℝ) {c d e x : ℝ} (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0)
    (h1 : (Interp.real.withExt E).fnDefined .arctanh (c * x)) (h2 : 0 < shiftedArg c d e x) :
    ShiftedAt (Interp.real.withExt E) {x | x < 1} c d e x := by
  have h1 : -1 < c * x ∧ c * x < 1 := h1
  have h3 : 0 < 2 * (1 + c * x)⁻¹ := mul_pos two_pos (inv_pos.2 (by linarith))
  rw [shiftedArg, mul_inv_rev] at h2
  exact ⟨shifted_denominators h, by linarith, ⟨h3, show _ < _ by linarith⟩, h2,
    show _ < _ by linarith⟩

theorem shiftedAt_complex (E : Ext ℂ) {c d e x : ℂ} (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0)
    (h1 : (offLog E).fnDefined .arctanh (c * x)) (h2 : shiftedArg c d e x ∈ Complex.slitPlane) :
    ShiftedAt (offLog E) Heads.polyLogPlane c d e x := by
  have h1 : 1 + c * x ∈ Complex.slitPlane ∧ 1 - c * x ∈ Complex.slitPlane := h1
  have h3 : 2 * (1 + c * x)⁻¹ ∈ Complex.slitPlane := by
    have h3 := Complex.mem_slitPlane_iff.1 (inv_mem_slitPlane h1.1)
    exact Complex.mem_slitPlane_iff.2 (h3.imp (fun h => by simpa using h) fun h => by simpa using h)
  have hp : ∀ z ∈ Complex.slitPlane, 1 + -z ∈ Heads.polyLogPlane := fun z hz =>
    by simpa [sub_eq_add_neg] using one_sub_mem_polyLogPlane (E := E) z hz
  rw [shiftedArg, mul_inv_rev] at h2
  exact ⟨shifted_denominators h, Complex.slitPlane_ne_zero h1.1, ⟨h3, hp _ h3⟩, h2, hp _ h2⟩

/-- With one point the rules over ℝ keep an interval: the argument is positive for `c x` near 1. -/
theorem shifted_covers {c d e : ℝ} (hc : c ≠ 0) (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0) :
    ∃ s, ∀ᶠ v in 𝓝 s, (-1 < c * v ∧ c * v < 1) ∧ d + e * v ≠ 0 ∧ 0 < shiftedArg c d e v := by
  have h0 := (shifted_denominators h).1
  have h1 : ∀ᶠ δ : ℝ in 𝓝 0, 0 < (c * d + e - e * δ) * (c * d + e) := by
    refine (Continuous.tendsto (by fun_prop) 0).eventually (lt_mem_nhds ?_)
    simpa using mul_self_pos.2 h0
  have h1' : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨δ, h2, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h1').exists
  have h5 : c * ((1 - δ) / c) = 1 - δ := mul_div_cancel₀ _ hc
  have h6 : 0 < shiftedArg c d e ((1 - δ) / c) := by
    have : shiftedArg c d e ((1 - δ) / c) =
        2 * ((c * d + e - e * δ) * (c * d + e)) * ((c * d + e) ^ 2 * (2 - δ))⁻¹ := by
      have h7 : (2 : ℝ) - δ ≠ 0 := by linarith
      rw [shiftedArg, h5, show 1 + (1 - δ) = 2 - δ by ring]
      field_simp
      ring
    rw [this]
    exact mul_pos (mul_pos two_pos h2) (inv_pos.2 (mul_pos (by positivity) (by linarith)))
  have h8 : ContinuousAt (fun v => shiftedArg c d e v) ((1 - δ) / c) := by
    have : (c * d + e) * (1 + c * ((1 - δ) / c)) ≠ 0 := mul_ne_zero h0 (by rw [h5]; linarith)
    unfold shiftedArg
    fun_prop (disch := assumption)
  have h9 : Tendsto (fun v => c * v) (𝓝 ((1 - δ) / c)) (𝓝 (1 - δ)) := by
    have h9 := ((hasDerivAt_id' ((1 - δ) / c)).const_mul c).continuousAt.tendsto
    simpa only [h5] using h9
  refine ⟨(1 - δ) / c, ?_⟩
  filter_upwards [h8.eventually (lt_mem_nhds h6), h9.eventually (Ioo_mem_nhds
    (show -1 < 1 - δ by linarith) (show 1 - δ < 1 by linarith))] with v hv hv'
  refine ⟨hv', fun h => hv.ne' ?_, hv⟩
  simp [shiftedArg, h]

/-- The set left out over ℂ is thin. -/
theorem shifted_varies {c d e t : ℂ} (hc : c ≠ 0) (h : c ^ 2 * d ^ 2 + -e ^ 2 ≠ 0)
    (ht : ∀ᶠ v in 𝓝 t, 1 + c * v ≠ 0) : Varies t fun v => shiftedArg c d e v := by
  obtain ⟨h1, h2⟩ := shifted_denominators h
  refine ((Varies.moebius (a := d) (b := e) (c := 1) (d := c) (by
    intro h; exact h2 (by linear_combination -h)) ht).const_mul (c := 2 * c * (c * d + e)⁻¹)
    (by simp [hc, h1])).congr fun v => ?_
  rw [shiftedArg, mul_inv]
  ring

theorem rule5_covers (E : Ext ℝ) : CutCovers (Interp.real.withExt E) (PowerExt.realWith E) "x"
    rule5.conditions rule5.body rule5.offCutReal := by
  intro env hcs _
  have K := PowerCalc.realWith E
  have h := hcs _ (List.mem_cons_self (l := rule5.conditions.tail))
  simp [CondF, DefinedF, evalF, K.pow_two] at h
  obtain ⟨s, hs⟩ := shifted_covers (ne_of_condF hcs "c" (by simp [rule5])) h
  refine ⟨s, hs.mono fun v hv => (definedF_cutAway_real _ _).2 ⟨?_, ?_⟩⟩
  · simp [rule5, DefinedF, evalF, intValue?_eq, hv.2.1, Interp.withExt, Interp.real]
    exact ⟨⟨hv.1, .inl ⟨2, by norm_num, fun h => absurd h (by norm_num)⟩⟩, .inl ⟨-1, by norm_num⟩⟩
  · have h1 := hv.2.2
    simp [shiftedArg] at h1
    simp [rule5, DefinedF, evalF, K.pow_neg_one]
    exact ⟨.inl ⟨(shifted_denominators h).1, fun h => by linarith [hv.1.1]⟩, h1⟩

/-- RUBI 7.3.1 #13 over ℝ, where the argument of its second logarithm is positive. -/
theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨polyLog_supported_real, fun E hE => ⟨rule5_covers E, show AntiderivHoldsUnderF _ _ "x"
      rule5.conditions (cutAway rule5.body rule5.offCutReal) rule5.result from antiderivHoldsUnderF_cutAway half_real
    fun env hcs t hF => by
      have K := PowerCalc.realWith E
      refine rule5_near K (invCalc_realWith E) (PolyLogCalc.real hE)
        (fun z hz => ⟨(show 0 < z from hz).ne', Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)
        (ne_of_condF hcs "c" (by simp [rule5])) (ne_of_condF hcs "e" (by simp [rule5]))
        (hF.mono fun v hv => hv.1) (hF.mono fun v hv => ?_)
      have h := hcs _ (List.mem_cons_self (l := rule5.conditions.tail))
      have h1 := (hv.2 _ (List.mem_singleton.2 rfl)).2
      have h2 := hv.1
      simp [rule5, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one] at h h1 h2
      exact shiftedAt_real E h h2.1 (by simpa [shiftedArg] using h1)⟩⟩

/-- RUBI 7.3.1 #13 over ℂ, off the cut of its second logarithm. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_offCut_result (by decide) polyLog_supported_complex (fun E _ =>
    cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      have h := hcs _ (List.mem_cons_self (l := rule5.conditions.tail))
      have hc := ne_of_condF hcs "c" (by simp [rule5])
      simp [rule5, CondF, DefinedF, evalF, K.pow_two] at h
      have h1 : ∀ᶠ v in 𝓝 t, 1 + env "c" * v ≠ 0 := hF.mono fun v hv => by
        simp [rule5, DefinedF, evalF] at hv
        exact Complex.slitPlane_ne_zero hv.1.1
      refine ⟨h1.mono fun v hv => ?_, (shifted_varies hc h h1).congr fun v => ?_⟩
      · simp [rule5, DefinedF, evalF, hv, (shifted_denominators h).1]
      · simp [rule5, evalF, K.pow_neg_one, shiftedArg])
    fun E hE env hcs t hF h => by
      have K := (Laws.offLog E).pow
      refine rule5_near K (invCalc_offLog E) (PolyLogCalc.offLog hE)
        (fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩)
        (ne_of_condF hcs "c" (by simp [rule5])) (ne_of_condF hcs "e" (by simp [rule5])) hF
        ((hF.and h).mono fun v hv => ?_)
      have h0 := hcs _ (List.mem_cons_self (l := rule5.conditions.tail))
      have h1 := hv.2 _ (List.mem_singleton.2 rfl)
      have h2 := hv.1
      simp [rule5, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one] at h0 h1 h2
      exact shiftedAt_complex E h0 h2.1 (by simpa [shiftedArg] using h1)

theorem rule7_covers (E : Ext ℝ) : CutCovers (Interp.real.withExt E) (PowerExt.realWith E) "x"
    rule7.conditions rule7.body rule7.offCutReal := by
  intro env hcs _
  have K := PowerCalc.realWith E
  have h := hcs _ (List.mem_cons_self (l := rule7.conditions.tail))
  simp [CondF, DefinedF, evalF, K.pow_two] at h
  obtain ⟨s, hs⟩ := shifted_covers (ne_of_condF hcs "c" (by simp [rule7])) h
  refine ⟨s, hs.mono fun v hv => (definedF_cutAway_real _ _).2 ⟨?_, ?_⟩⟩
  · simp [rule7, DefinedF, evalF, intValue?_eq, hv.2.1, Interp.withExt, Interp.real]
    exact ⟨⟨hv.1, .inl ⟨3, by norm_num, fun h => absurd h (by norm_num)⟩⟩, .inl ⟨-1, by norm_num⟩⟩
  · have h1 := hv.2.2
    simp [shiftedArg] at h1
    simp [rule7, DefinedF, evalF, K.pow_neg_one]
    exact ⟨.inl ⟨(shifted_denominators h).1, fun h => by linarith [hv.1.1]⟩, h1⟩

/-- RUBI 7.3.1 #15 over ℝ, where the argument of its second logarithm is positive. -/
theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨polyLog_supported_real, fun E hE => ⟨rule7_covers E, show AntiderivHoldsUnderF _ _ "x"
      rule7.conditions (cutAway rule7.body rule7.offCutReal) rule7.result from antiderivHoldsUnderF_cutAway half_real
    fun env hcs t hF => by
      have K := PowerCalc.realWith E
      refine rule7_near K (invCalc_realWith E) (PolyLogCalc.real hE)
        (fun z hz => ⟨(show 0 < z from hz).ne', Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)
        (ne_of_condF hcs "c" (by simp [rule7])) (ne_of_condF hcs "e" (by simp [rule7]))
        (hF.mono fun v hv => hv.1) (hF.mono fun v hv => ?_)
      have h := hcs _ (List.mem_cons_self (l := rule7.conditions.tail))
      have h1 := (hv.2 _ (List.mem_singleton.2 rfl)).2
      have h2 := hv.1
      simp [rule7, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one] at h h1 h2
      exact shiftedAt_real E h h2.1 (by simpa [shiftedArg] using h1)⟩⟩

/-- RUBI 7.3.1 #15 over ℂ, off the cut of its second logarithm. -/
theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  holdsFX_offCut_result (by decide) polyLog_supported_complex (fun E _ =>
    cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      have h := hcs _ (List.mem_cons_self (l := rule7.conditions.tail))
      have hc := ne_of_condF hcs "c" (by simp [rule7])
      simp [rule7, CondF, DefinedF, evalF, K.pow_two] at h
      have h1 : ∀ᶠ v in 𝓝 t, 1 + env "c" * v ≠ 0 := hF.mono fun v hv => by
        simp [rule7, DefinedF, evalF] at hv
        exact Complex.slitPlane_ne_zero hv.1.1
      refine ⟨h1.mono fun v hv => ?_, (shifted_varies hc h h1).congr fun v => ?_⟩
      · simp [rule7, DefinedF, evalF, hv, (shifted_denominators h).1]
      · simp [rule7, evalF, K.pow_neg_one, shiftedArg])
    fun E hE env hcs t hF h => by
      have K := (Laws.offLog E).pow
      refine rule7_near K (invCalc_offLog E) (PolyLogCalc.offLog hE)
        (fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩)
        (ne_of_condF hcs "c" (by simp [rule7])) (ne_of_condF hcs "e" (by simp [rule7])) hF
        ((hF.and h).mono fun v hv => ?_)
      have h0 := hcs _ (List.mem_cons_self (l := rule7.conditions.tail))
      have h1 := hv.2 _ (List.mem_singleton.2 rfl)
      have h2 := hv.1
      simp [rule7, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one] at h0 h1 h2
      exact shiftedAt_complex E h0 h2.1 (by simpa [shiftedArg] using h1)

end OSR.Rubi.S7_3_3
