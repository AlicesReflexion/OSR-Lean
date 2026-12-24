module

public import OSR.Rubi.C3.S3_5.Proofs6
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: `ln(u)` and `ln(u)/(a + b x)` over ℂ, off the branch cuts (core v2 layout,
docs/core-v2.md)

The condition is on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule32` over ℂ, off the branch cut, where the inner function is not constant. -/
def rule32_nonconstant : CRule := {rule32 with
  id := rule32.id ++ "_nonconstant"
  conditions := rule32.conditions ++ onFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.fn "u" (.args [.var "x"])) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rule32_nonconstant` uses, with their registered meanings. -/
noncomputable def rule32_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- RUBI 3.5 #25 over ℂ, off the branch cut of `ln(u)`. -/
theorem rule32_nonconstant_v2fractional_complex : CRule.HoldsFX rule32_nonconstant.heads
    rule32_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule32_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule32_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule32_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule32_nonconstant, rule32, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
        evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, dd _, dn _] at hc ht he
      obtain ⟨⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨hu, u0⟩ := ht
      have Du := (eventually_eventually_nhds.2 hu).mono fun v h => du v h
      have Nu := Filter.not_eventually.2 (nu t hu u0)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Du Nu).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => antiderivRecHoldsF_conditions (rule32_reduction (Laws.offLog E)
      (Toolkit.LogCalc.offLog E) (.lnOffLog E)
      (readsDerivative_complex (by simp [rule32_nonconstant.heads]) hE).offLog
      (readsDifferentiable_complex (by simp [rule32_nonconstant.heads]) hE).offLog)
      fun _ hc _ _ c hm => hc c (List.mem_append_left _ hm)

/-- `rule33` over ℂ, off the branch cuts, where the inner function is not constant. -/
def rule33_nonconstant : CRule := {rule33 with
  id := rule33.id ++ "_nonconstant"
  conditions := rule33.conditions ++ onFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .mul (.fn "u" (.args [.var "x"]))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"])),
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]}

/-- The heads `rule33_nonconstant` uses, with their registered meanings. -/
noncomputable def rule33_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- RUBI 3.5 #26 over ℂ, off the branch cuts of `ln(u)` and `ln(a + b x)`. -/
theorem rule33_nonconstant_v2fractional_complex : CRule.HoldsFX rule33_nonconstant.heads
    rule33_nonconstant .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule33_nonconstant.heads,
      Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule33_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule33_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      have hb := ne_of_condF hc "b" (by simp [rule33_nonconstant, rule33])
      simp [rule33_nonconstant, rule33, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
        evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, dd _, dn _,
        Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, du⟩, -, -, nu⟩ := hc
      obtain ⟨⟨hu, u0⟩, h0⟩ := ht
      have K := PowerCalc.complexWith E
      have Du := (eventually_eventually_nhds.2 hu).mono fun v h => du v h
      have Nu := Filter.not_eventually.2
        (nu t hu (u0.mono fun _ h => h) (h0.mono fun _ h => K.ne_of_closed_neg_one h))
      rcases he with rfl | rfl
      · exact ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Du Nu).congr fun v => by simp [evalF, evalArgsF]⟩
      · exact ⟨.of_forall fun v => by simp [DefinedF],
          (((Varies.var t).const_mul hb).const_add (env "a")).congr fun v => by simp [evalF]⟩)
    fun E hE env hc t hF hcut => by
      have rd := (readsDerivative_complex (by simp [rule33_nonconstant.heads]) hE).offLog
      have dd := (readsDifferentiable_complex (by simp [rule33_nonconstant.heads]) hE).offLog
      have K := (Laws.offLog E).pow
      have hb := ne_of_condF hc "b" (by simp [rule33_nonconstant, rule33])
      have du := hc _ (List.mem_cons_self)
      simp [rule33_nonconstant, rule33, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns,
        evalBodies, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, recEnv, dd _,
        K.pow_neg_one] at du hF hcut ⊢
      obtain ⟨⟨hu, lu⟩, -⟩ := hF
      obtain ⟨-, la⟩ := hcut
      have hd := (eventually_eventually_nhds.2 hu).mono fun v h => (rd.at h (du.2 v h)).1.2
      have u0 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
      refine ⟨⟨⟨la, du.1, hd⟩, hu, u0.mono fun _ h => .inl h⟩, fun Φ hΦ => ⟨⟨⟨la, hu, lu⟩, .inl hb⟩, ?_⟩⟩
      have H1 := (rd.at hu (du.2 t hu)).2
      have lc := Toolkit.LogCalc.offLog E
      have H2 := chain (f := fun v => (offLog E).ext.fn "u" [v]) (lc.ln _ lu.self_of_nhds) H1
      have H3 := chain (f := fun v => env "a" + env "b" * v) (lc.ln _ la.self_of_nhds)
        (((hasDerivAt_id' t).const_mul (env "b")).const_add _)
      refine (((H3.fun_mul H2).mul_const (env "b")⁻¹).fun_add
        ((hΦ.const_mul (env "b")⁻¹).fun_neg)).congr_deriv ?_
      have h1 := mul_inv_cancel₀ hb
      linear_combination (offLog E).ln ((offLog E).ext.fn "u" [t]) * (env "a" + env "b" * t)⁻¹ * h1

end OSR.Rubi.S3_5
