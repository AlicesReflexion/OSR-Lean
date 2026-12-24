module

public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Rubi.C8.S8_3.Lemmas2
public import OSR.Rubi.C8.S8_3.Stated
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.LogarithmSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: `ExpIntegralEi (d (a + b ln(c x ^ n))) / x` (core v2 layout, docs/core-v2.md)

RUBI's result has no integral: it is `1/n ExpIntegralEi (d (a + b ln(c x ^ n)))`, whose derivative is another
function.  With the integral, `1/n (∫ ExpIntegralEi (d (a + b y)) dy)[y = ln(c x ^ n)]`, the formula holds. -/

namespace OSR.Rubi.S8_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `ExpIntegralEi (d (a + b y))`. -/
abbrev linearLn (y : Expr) : Expr :=
  .head ⟨"rubi1", "ExpIntegralEi"⟩
    (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") y)))])

/-- `rule22` with the integral that RUBI's result leaves out. -/
def rule22_corrected : CRule := {rule22 with
  id := rule22.id ++ "_corrected"
  shape := .antiderivSubst
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", linearLn (.var "x"))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]}

noncomputable def rule22_corrected.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

theorem rule22_corrected_v2fractional_real :
    CRule.HoldsFX rule22_corrected.heads rule22_corrected .real :=
  holdsFX_ln_real (H' := linearLn (.app1 .ln monomialE)) (H := linearLn (.var "x")) rfl
    (by simp [Supported, rule22_corrected.heads, Heads.expIntegralEi]) (by simp [rule22_corrected])
    fun E env v => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF]

theorem rule22_corrected_v2fractional_complex :
    CRule.HoldsFX rule22_corrected.heads rule22_corrected .complex :=
  holdsFX_ln_complex (H' := linearLn (.app1 .ln monomialE)) (H := linearLn (.var "x")) rfl (by decide)
    (by simp [Supported, rule22_corrected.heads, Heads.expIntegralEi]) (by simp [rule22_corrected])
    (by simp [rule22_corrected]) (by decide) (by decide)
    fun E env v => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF]

/-! ### `ExpIntegralEi[b x] / x`

`ExpIntegralEi[b x] + ExpIntegralE[1, -b x]` is locally constant: it is `0` over ℝ, where `b x < 0`, and
`π i` or `-π i` over ℂ. -/

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {Ei : 𝕜 → 𝕜} {E1 : 𝕜 → 𝕜 → 𝕜}
  {D : Set 𝕜} {D1 : 𝕜 → Set 𝕜}

theorem hasDerivAt_ei_add_e1 (ei : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp D)
    (ec : ExpIntegralECalc I E1 D1) (es : ExpIntegralEStep I E1 D1) {b t : 𝕜} (h1 : b * t ∈ D)
    (h2 : ∀ s, -(b * t) ∈ D1 s) : HasDerivAt (fun v => Ei (b * v) + E1 1 (-(b * v))) 0 t := by
  obtain ⟨g, hg, hg'⟩ := ei.deriv _ h1
  have h0 : b * t ≠ 0 := neg_ne_zero.1 (ec.ne_zero _ _ (h2 1))
  have h3 := es.step _ (h2) 0
  rw [neg_neg, zero_mul, sub_zero] at h3
  have hb : HasDerivAt (fun v => b * v) b t := by simpa using (hasDerivAt_id' t).const_mul b
  refine ((hg.comp t hb).fun_add ((ec.deriv 1 _ (h2 1)).comp t hb.fun_neg)).congr_deriv ?_
  rw [add_neg_cancel]
  have h4 : g = -E1 0 (-(b * t)) := mul_right_cancel₀ h0 (by linear_combination hg' - h3)
  rw [h4]
  ring

/-- The formula with a function `l` that has the derivative `1 / x`. -/
theorem hasDerivAt_ln_mul_ei (ei : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp D)
    (ec : ExpIntegralECalc I E1 D1) (es : ExpIntegralEStep I E1 D1) {l Φ : 𝕜 → 𝕜} {b t : 𝕜}
    (h1 : b * t ∈ D) (h2 : ∀ s, -(b * t) ∈ D1 s) (hl : HasDerivAt l t⁻¹ t)
    (hΦ : HasDerivAt Φ (E1 1 (-(b * t)) * t⁻¹) t) :
    HasDerivAt (fun v => l v * (Ei (b * v) + E1 1 (-(b * v))) + -Φ v) (Ei (b * t) * t⁻¹) t :=
  ((hl.fun_mul (hasDerivAt_ei_add_e1 ei ec es h1 h2)).fun_add hΦ.fun_neg).congr_deriv (by ring)
end

/-- RUBI 8.3 #11, over ℂ off the cuts of `ln(x)` and `ExpIntegralE[1, -b x]`. -/
theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex := by
  refine ⟨by simp [Supported, rule11.heads, Heads.expIntegralEi, Heads.expIntegralE], fun E hE =>
    ⟨cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_,
    antiderivRecHoldsF_cutAway half_complex fun env hcs t hF => ?_⟩⟩
  · have hb := ne_of_condF hcs "b" (by simp [rule11])
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨.of_forall fun _ => trivial, (Varies.var t).congr fun v => by simp [evalF]⟩
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun _ => by simp [DefinedF],
        ((Varies.var t).const_mul (neg_ne_zero.2 hb)).congr fun v => by simp [evalF]⟩
  have K := PowerCalc.complexWith E
  have ei := expIntegralEiCalc_complex (E := E) (hE.single (by simp [rule11.heads]))
  have ec := ExpIntegralECalc.complex (E := E) (hE.single (by simp [rule11.heads]))
  simp [rule11, CRule.offCut, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ei.head, ei.dom, ec.head,
    ec.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, b * x ∈ Complex.slitPlane := ‹_›
  have hx : ∀ᶠ x in 𝓝 t, x ∈ Complex.slitPlane := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, -(b * x) ∈ Complex.slitPlane := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, -(b * x) ∈ Heads.ExpIntegralEDomain 1 := hn.mono fun x h => .inl h
  have h2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ (PowerExt.complexWith E).powDefined x (-1) :=
    hx.mono fun x h => .inl (Complex.slitPlane_ne_zero h)
  have h3 : ∀ᶠ x in 𝓝 t, (Interp.complex.withExt E).lnDefined x :=
    hx.mono fun x h => Complex.slitPlane_ne_zero h
  refine ⟨by from_hyps, fun Φ H => ⟨by from_hyps, ?_⟩⟩
  exact hasDerivAt_ln_mul_ei ei ec (ExpIntegralEStep.complex E) hD.self_of_nhds
    (fun s => .inl hn.self_of_nhds) (Complex.hasDerivAt_log hx.self_of_nhds) H

/-- `rule11` for ℝ, with `ln |x|` instead of `ln(x)`.  `ExpIntegralE[1, -b x]` has a value for `b x < 0`
only. -/
def rule11_corrected : CRule := {rule11 with
  id := rule11.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.app2 .add (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))])))) (.app2 .mul (.int (-1)) (.var "I1")))
  offCutReal := [(.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]
  offCutComplex := []}

noncomputable def rule11_corrected.heads : List OSR.HeadSem :=
  [OSR.Heads.expIntegralEi, OSR.Heads.expIntegralE]

theorem rule11_corrected_v2fractional_real :
    CRule.HoldsFX rule11_corrected.heads rule11_corrected .real := by
  refine ⟨by simp [Supported, rule11_corrected.heads, Heads.expIntegralEi, Heads.expIntegralE],
    fun E hE => ⟨fun env hcs _ => ?_, antiderivRecHoldsF_cutAway half_real fun env hcs t hF => ?_⟩⟩ <;>
  have K := PowerCalc.realWith E <;>
  have ei := expIntegralEiCalc_real (E := E) (hE.single (by simp [rule11_corrected.heads])) <;>
  have ec := ExpIntegralECalc.real (E := E) (hE.single (by simp [rule11_corrected.heads]))
  · have hb := ne_of_condF hcs "b" (by simp [rule11_corrected, rule11])
    have h : ∀ᶠ v in 𝓝 (-(env "b")⁻¹), 0 < -(env "b" * v) :=
      ((continuous_const.mul continuous_id).neg.tendsto _).eventually (lt_mem_nhds (by simp [hb]))
    refine ⟨_, h.mono fun v hv => (definedF_cutAway_real _ _).2 ?_⟩
    have h1 : env "b" * v ≠ 0 := (neg_pos.1 hv).ne
    have h2 := right_ne_zero_of_mul h1
    simp [rule11_corrected, rule11, DefinedF, DefinedArgsF, evalF, evalArgsF, ei.dom, h2, hb, neg_pos.1 hv]
  simp [rule11_corrected, rule11, CRule.offCut, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ei.head,
    ei.dom, ec.head, ec.dom, K.pow_neg_one, ln_abs_real, absDefined_real, lnDefined_abs_real] at hcs hF ⊢
  generalize env "b" = b at *
  casesm* _ ∧ _
  have hx : ∀ᶠ x in 𝓝 t, ¬x = 0 := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, b * x < 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, -(b * x) ∈ Heads.RealExpIntegralEDomain 1 :=
    hn.mono fun x h => .inl (neg_pos.2 h)
  have h2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ (PowerExt.realWith E).powDefined x (-1) := hx.mono fun x h => .inl h
  refine ⟨by from_hyps, fun Φ H => ⟨by from_hyps, ?_⟩⟩
  exact hasDerivAt_ln_mul_ei ei ec (ExpIntegralEStep.real E) hn.self_of_nhds.ne
    (fun s => .inl (neg_pos.2 hn.self_of_nhds)) (Real.hasDerivAt_log hx.self_of_nhds) H

end

end OSR.Rubi.S8_3
