import OSRTest.Discovery.Stated
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.NoCommonDomain
import OSR.Toolkit.OffCutThin

/-! Fixture proofs of `OSRTest/Discovery.lean` (the `proofs_module` of every fixture row). -/

namespace OSRTest.Discovery.Fix

open OSR OSR.Calculus

theorem good_v2_real : CRule.HoldsX good.heads good .real := OSRTest.CoreV2.r91n12_holds

/-- False for `a = 2`, `u = 1`: the result is off by a factor of `a`. -/
theorem bad_v2_counterexample_real : ¬ CRule.HoldsX bad.heads bad .real :=
  OSRTest.CoreV2.r91n12Wrong_refuted

/-- Must fail: the right name with the wrong type. -/
theorem wrongType_v2_real : CRule.HoldsX [] wrongType .real := OSRTest.CoreV2.r91n12_holds

-- Must fail: a counterexample without a docstring.
theorem noDoc_v2_counterexample_real : ¬ CRule.HoldsX noDoc.heads noDoc .real :=
  OSRTest.CoreV2.r91n12Wrong_refuted

/-- -/
theorem emptyDoc_v2_counterexample_real : ¬ CRule.HoldsX emptyDoc.heads emptyDoc .real :=
  OSRTest.CoreV2.r91n12Wrong_refuted

/-- Must fail: a v1 statement of a rule that is not v1. -/
theorem vacuous_real : True := trivial

/-- Must fail: a v1 statement of a rule with excluded points. -/
theorem excluded_real : excluded.Holds .real := by
  intro env _ t _
  exact ⟨.of_forall fun _ => trivial, by simpa [excluded, eval] using hasDerivAt_id' t⟩

open OSR.FractionalPower OSR.Toolkit Filter Topology

theorem holds_off (E : Ext ℝ) (es : List OSR.Expr) :
    AntiderivHoldsUnderF (Interp.real.withExt E) (PowerExt.realWith E) "x" [] (cutAway (.int 1) es)
      (.var "x") := fun env _ t _ =>
  ⟨.of_forall fun _ => trivial, by simpa [evalF_cutAway, evalF] using hasDerivAt_id' t⟩

theorem offCutThin_offCutThin_real : offCutThin.OffCutThinReal offCutThin.heads := by
  intro E _ env _ t _
  refine (mem_closure_iff_frequently.1 (dense_compl_singleton (0 : ℝ) t)).mono fun s hs => ?_
  filter_upwards [isOpen_ne.mem_nhds hs] with v hv
  exact (definedF_cutAway_real _ _).2 ⟨trivial, by
    simpa [offCutThin, DefinedF, evalF] using mul_self_pos.2 hv⟩

theorem offCutThin_v2fractional_real : CRule.HoldsFX offCutThin.heads offCutThin .real :=
  ⟨by simp [Supported, offCutThin.heads], fun E hE =>
    ⟨(offCutThin_offCutThin_real E hE).covers, holds_off E _⟩⟩

theorem half_covers (E : Ext ℝ) : CutCovers (Interp.real.withExt E) (PowerExt.realWith E) "x" []
    (.int 1) [.var "x"] := fun env _ _ => ⟨1, by
  filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with v hv
  exact (definedF_cutAway_real _ _).2 ⟨trivial, by simpa [DefinedF, evalF] using hv⟩⟩

theorem offCutHalf_v2fractional_real : CRule.HoldsFX offCutHalf.heads offCutHalf .real :=
  ⟨by simp [Supported, offCutHalf.heads], fun E _ => ⟨half_covers E, holds_off E _⟩⟩

/-- What `offCutHalf` leaves out does contain an interval. -/
theorem offCutHalf_not_thin : ¬ offCutHalf.OffCutThinReal offCutHalf.heads := fun h => by
  obtain ⟨s, h1, h2⟩ := ((h Ext.none (by simp [Ext.Admits, offCutHalf.heads]) (fun _ => 0)
    (by simp [offCutHalf, offCutThin]) (-1 : ℝ) (.of_forall fun _ => trivial)).and_eventually
      (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).exists
  have h3 := ((definedF_cutAway_real _ _).1 h1.self_of_nhds).2 (.var "x")
    (by simp [offCutHalf])
  simp [evalF, DefinedF, offCutHalf, offCutThin] at h3
  linarith

theorem offCutHalfWrong_v2fractional_real :
    CRule.HoldsFX offCutHalfWrong.heads offCutHalfWrong .real :=
  ⟨by simp [Supported, offCutHalfWrong.heads], fun E _ => ⟨half_covers E, holds_off E _⟩⟩

/-- Must fail: the right name for the weaker statement. -/
theorem offCutHalfWrong_offCutThin_real (E : Ext ℝ) : CutCovers (Interp.real.withExt E)
    (PowerExt.realWith E) "x" [] (.int 1) [.var "x"] := half_covers E

/-- Must fail: the rule itself is not proved. -/
theorem offCutUnproved_offCutThin_real : offCutUnproved.OffCutThinReal offCutUnproved.heads :=
  offCutThin_offCutThin_real

theorem noCommon_no_common_real_domain : noCommon.NoCommonRealDomain [] := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF ⟨w, hw, hG, _⟩ => ?_
  have hx : w "x" = v := by rw [hw "x" (by simp [noCommon])]; simp [noCommon]
  simp [noCommon, FractionalPower.DefinedF, FractionalPower.evalF, hx, Interp.withExt,
    Interp.real] at hF hG
  linarith

/-- Not exported: the rule is not applicable over ℝ. -/
theorem noCommon_counterexample_real : ¬ noCommon.Holds .real := by
  intro h
  have h1 := (h (fun _ => 1) (by simp [noCommon]) (1 : ℝ) (by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    simpa [noCommon, Defined, eval, Interp.real] using hv)).1.self_of_nhds
  simp [noCommon, Defined, eval, Interp.real] at h1
  linarith

/-- Must fail: the right name with the wrong type. -/
theorem noCommonWrong_no_common_real_domain : noCommon.NoCommonRealDomain [] :=
  noCommon_no_common_real_domain

end OSRTest.Discovery.Fix
