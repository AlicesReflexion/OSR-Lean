module

public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: the substitution `y = c x^n`, for every exponent, over ℝ and over ℂ off the cut of `ln(c x^n)` -/

namespace OSR.Rubi.S6_7_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem logPower_realWith (E : Ext ℝ) : LogPower (Interp.real.withExt E) (PowerExt.realWith E) :=
  ⟨LogPower.real.defined, LogPower.real.exp_ln⟩

theorem logPower_offLog (E : Ext ℂ) : LogPower (offLog E) (offLogPower E) :=
  ⟨fun _ _ h => .inl h, fun u q h => (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h) q).trans
    (by rw [mul_comm]; rfl)⟩

/-- Where `ln u` is defined, a power of `u` is an exponential. -/
theorem log_value {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (X : LogPower I P)
    {u : 𝕜} (p : 𝕜) (h : I.lnDefined u) : P.powDefined u p ∧ P.pow u p = I.exp (p * I.ln u) :=
  ⟨X.defined u p h, X.exp_ln u p h⟩

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals rule13.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule13.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule13])
      (by simp [rule13]) (by decide) (by decide))
    fun E _ => rule13_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule14_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals rule14.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule14.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule14])
      (by simp [rule14]) (by decide) (by decide))
    fun E _ => rule14_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule25_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals rule25.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule25.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule25])
      (by simp [rule25]) (by decide) (by decide))
    fun E _ => rule25_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule26_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals rule26.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule26.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule26])
      (by simp [rule26]) (by decide) (by decide))
    fun E _ => rule26_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule33_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals rule33.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule33.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule33])
      (by simp [rule33]) (by decide) (by decide))
    fun E _ => rule33_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule34_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals rule34.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule34.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule34])
      (by simp [rule34]) (by decide) (by decide))
    fun E _ => rule34_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule37_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals rule37.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads], fun E _ => rule37_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule37.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule37])
      (by simp [rule37]) (by decide) (by decide))
    fun E _ => rule37_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule38_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals rule38.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule38.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule38])
      (by simp [rule38]) (by decide) (by decide))
    fun E _ => rule38_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule43_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals rule43.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule43.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule43])
      (by simp [rule43]) (by decide) (by decide))
    fun E _ => rule43_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule44_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals rule44.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule44.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule44])
      (by simp [rule44]) (by decide) (by decide))
    fun E _ => rule44_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule49_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule49.conditions rule49.body rule49.result rule49.integrals rule49.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule49_v2fractional_real : CRule.HoldsFX rule49.heads rule49 .real :=
  ⟨by simp [Supported, rule49.heads], fun E _ => rule49_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule49.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule49])
      (by simp [rule49]) (by decide) (by decide))
    fun E _ => rule49_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

theorem rule50_weight (K : PowerCalc I P) (X : LogPower I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals rule50.substs :=
  Weight.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun E _ => rule50_weight (.realWith E) (logPower_realWith E) (PowerAlg.realWith E)⟩

theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule50.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule50])
      (by simp [rule50]) (by decide) (by decide))
    fun E _ => rule50_weight (Laws.offLog E).pow (logPower_offLog E) (Laws.offLog E).alg

end

end OSR.Rubi.S6_7_8
