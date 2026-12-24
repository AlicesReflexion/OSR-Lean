module

public import OSR.Rubi.C5.S5_3_7.Proofs13
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-!
# Rubi section 5.3.7: integration by parts with `arctan` and `ln` of arbitrary functions over ℂ, off the branch cuts

The conditions are on `u + 0 (...)`, which is `u` where the integrand has a value.
-/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `listRule76` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def listRule76_nonconstant : CRule := {listRule76 with
  id := listRule76.id ++ "_nonconstant"
  conditions := listRule76.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .mul (.fn "v" (.args [.var "x"])) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))]}

noncomputable def listRule76_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule76_nonconstant_v2fractional_complex : CRule.HoldsFX listRule76_nonconstant.heads
    listRule76_nonconstant .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule76_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [listRule76_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [listRule76_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [listRule76_nonconstant, listRule76, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨-, ⟨-, da⟩, -, na⟩ := hc
      obtain ⟨hk, ha, la⟩ := ht
      have a1 := la.mono fun _ h => one_add_sq_ne h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 a1] with v ha hk a1
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      subst he
      exact ⟨ha.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_sq Da Na).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [listRule76_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (listRule76_differentiable_by_parts (Laws.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E)
        (readsDerivative_complex (by simp [listRule76_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [listRule76_nonconstant, listRule76_differentiable, listRule76, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨c0, ⟨-, da⟩, -, _na⟩ := hc
      obtain ⟨hk, ha, la⟩ := ht
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      exact ⟨c0, ⟨t, by tauto⟩, fun v ha la hk => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog la.self_of_nhds (by apply da v <;> assumption)⟩

/-- `listRule77` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def listRule77_nonconstant : CRule := {listRule77 with
  id := listRule77.id ++ "_nonconstant"
  conditions := listRule77.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .mul (.fn "v" (.args [.var "x"])) (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "u" (.args [.var "x"])) (.int (-1))) (.int 2)))]}

noncomputable def listRule77_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule77_nonconstant_v2fractional_complex : CRule.HoldsFX listRule77_nonconstant.heads
    listRule77_nonconstant .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule77_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [listRule77_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [listRule77_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [listRule77_nonconstant, listRule77, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨-, ⟨-, da⟩, -, na⟩ := hc
      obtain ⟨hk, ⟨ha, za⟩, la⟩ := ht
      have la := la.mono fun _ h => arctanDefined_inv h
      have a0 := za.mono fun _ h => (PowerCalc.complexWith E).ne_of_closed_neg_one h
      have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (one_add_sq_ne h.2)
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1] with v ha hk a0 a1
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      subst he
      exact ⟨(ha.and a0).mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_inv_sq Da Na a0).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [listRule77_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (listRule77_differentiable_by_parts (Laws.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E)
        (readsDerivative_complex (by simp [listRule77_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [listRule77_nonconstant, listRule77_differentiable, listRule77, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨c0, ⟨-, da⟩, -, _na⟩ := hc
      obtain ⟨hk, ⟨ha, za⟩, la⟩ := ht
      have la := la.mono fun _ h => arctanDefined_inv_offLog h
      have a0 := za.mono fun _ h => (Laws.offLog E).pow.ne_of_closed_neg_one h
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := a0.self_of_nhds
      exact ⟨c0, ⟨t, by tauto⟩, fun v ha a0 la hk => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          exact differentiableAt_arctan_offLog la.self_of_nhds (DifferentiableAt.fun_inv (by apply da v <;> assumption) a0.self_of_nhds)⟩

/-- `rule74` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule74_nonconstant : CRule := {rule74 with
  id := rule74.id ++ "_nonconstant"
  conditions := rule74.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .mul (.fn "v" (.args [.var "x"])) (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "u" (.args [.var "x"])) (.int (-1))) (.int 2)))]}

noncomputable def rule74_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule74_nonconstant_v2fractional_complex : CRule.HoldsFX rule74_nonconstant.heads
    rule74_nonconstant .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule74_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule74_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule74_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule74_nonconstant, rule74, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨-, ⟨-, da⟩, -, na⟩ := hc
      obtain ⟨hk, ⟨ha, za⟩, la⟩ := ht
      have la := la.mono fun _ h => arctanDefined_inv h
      have a0 := za.mono fun _ h => (PowerCalc.complexWith E).ne_of_closed_neg_one h
      have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (one_add_sq_ne h.2)
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1] with v ha hk a0 a1
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      subst he
      exact ⟨(ha.and a0).mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_inv_sq Da Na a0).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule74_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (rule74_differentiable_by_parts (Laws.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E)
        (readsDerivative_complex (by simp [rule74_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule74_nonconstant, rule74_differentiable, rule74, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨c0, ⟨-, da⟩, -, _na⟩ := hc
      obtain ⟨hk, ⟨ha, za⟩, la⟩ := ht
      have la := la.mono fun _ h => arctanDefined_inv_offLog h
      have a0 := za.mono fun _ h => (Laws.offLog E).pow.ne_of_closed_neg_one h
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := a0.self_of_nhds
      exact ⟨c0, ⟨t, by tauto⟩, fun v ha a0 la hk => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          exact differentiableAt_arctan_offLog la.self_of_nhds (DifferentiableAt.fun_inv (by apply da v <;> assumption) a0.self_of_nhds)⟩

/-- `listRule78` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def listRule78_nonconstant : CRule := {listRule78 with
  id := listRule78.id ++ "_nonconstant"
  conditions := listRule78.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def listRule78_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule78_nonconstant_v2fractional_complex : CRule.HoldsFX listRule78_nonconstant.heads
    listRule78_nonconstant .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule78_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [listRule78_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [listRule78_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [listRule78_nonconstant, listRule78, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, da⟩, ⟨-, na⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hk, ha, la⟩, hw, lw⟩ := ht
      have a1 := la.mono fun _ h => one_add_sq_ne h
      have w0 := lw.mono fun _ h => h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a1 w0
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a1 w0
        apply dw v <;> assumption
      have Nw := Filter.not_eventually.2 (by apply nw t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨ha.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_sq Da Na).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dw Nw).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [listRule78_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (listRule78_differentiable_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E) (.lnOffLog E)
        (readsDerivative_complex (by simp [listRule78_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [listRule78_nonconstant, listRule78_differentiable, listRule78, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, da⟩, ⟨-, _na⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hk, ha, la⟩, hw, lw⟩ := ht
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := hw.self_of_nhds
      have s4 := lw.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v ha la hk hw lw => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog la.self_of_nhds (by apply da v <;> assumption)⟩,
        ⟨t, by tauto⟩, fun v hw lw hk ha la => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lw.self_of_nhds (by apply dw v <;> assumption)⟩

/-- `listRule79` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def listRule79_nonconstant : CRule := {listRule79 with
  id := listRule79.id ++ "_nonconstant"
  conditions := listRule79.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "v" (.args [.var "x"])) (.int (-1))) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def listRule79_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule79_nonconstant_v2fractional_complex : CRule.HoldsFX listRule79_nonconstant.heads
    listRule79_nonconstant .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule79_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [listRule79_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [listRule79_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [listRule79_nonconstant, listRule79, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, da⟩, ⟨-, na⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hk, ⟨ha, za⟩, la⟩, hw, lw⟩ := ht
      have la := la.mono fun _ h => arctanDefined_inv h
      have a0 := za.mono fun _ h => (PowerCalc.complexWith E).ne_of_closed_neg_one h
      have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (one_add_sq_ne h.2)
      have w0 := lw.mono fun _ h => h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a0 a1 w0
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a0 a1 w0
        apply dw v <;> assumption
      have Nw := Filter.not_eventually.2 (by apply nw t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨(ha.and a0).mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_inv_sq Da Na a0).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dw Nw).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [listRule79_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (listRule79_differentiable_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E) (.lnOffLog E)
        (readsDerivative_complex (by simp [listRule79_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [listRule79_nonconstant, listRule79_differentiable, listRule79, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, da⟩, ⟨-, _na⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hk, ⟨ha, za⟩, la⟩, hw, lw⟩ := ht
      have la := la.mono fun _ h => arctanDefined_inv_offLog h
      have a0 := za.mono fun _ h => (Laws.offLog E).pow.ne_of_closed_neg_one h
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := a0.self_of_nhds
      have s4 := hw.self_of_nhds
      have s5 := lw.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v ha a0 la hk hw lw => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog la.self_of_nhds (DifferentiableAt.fun_inv (by apply da v <;> assumption) a0.self_of_nhds)⟩,
        ⟨t, by tauto⟩, fun v hw lw hk ha a0 la => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lw.self_of_nhds (by apply dw v <;> assumption)⟩

/-- `rule78` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def rule78_nonconstant : CRule := {rule78 with
  id := rule78.id ++ "_nonconstant"
  conditions := rule78.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rule78_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule78_nonconstant_v2fractional_complex : CRule.HoldsFX rule78_nonconstant.heads
    rule78_nonconstant .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule78_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule78_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule78_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule78_nonconstant, rule78, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, da⟩, ⟨-, na⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hk, ha, la⟩, hw, lw⟩ := ht
      have a1 := la.mono fun _ h => one_add_sq_ne h
      have w0 := lw.mono fun _ h => h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a1 w0
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a1 w0
        apply dw v <;> assumption
      have Nw := Filter.not_eventually.2 (by apply nw t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨ha.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_sq Da Na).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dw Nw).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule78_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (rule78_differentiable_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E) (.lnOffLog E)
        (readsDerivative_complex (by simp [rule78_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule78_nonconstant, rule78_differentiable, rule78, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, da⟩, ⟨-, _na⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hk, ha, la⟩, hw, lw⟩ := ht
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := hw.self_of_nhds
      have s4 := lw.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v ha la hk hw lw => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog la.self_of_nhds (by apply da v <;> assumption)⟩,
        ⟨t, by tauto⟩, fun v hw lw hk ha la => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lw.self_of_nhds (by apply dw v <;> assumption)⟩

/-- `rule79` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def rule79_nonconstant : CRule := {rule79 with
  id := rule79.id ++ "_nonconstant"
  conditions := rule79.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "v" (.args [.var "x"])) (.int (-1))) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rule79_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule79_nonconstant_v2fractional_complex : CRule.HoldsFX rule79_nonconstant.heads
    rule79_nonconstant .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule79_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule79_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule79_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule79_nonconstant, rule79, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, da⟩, ⟨-, na⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hk, ⟨ha, za⟩, la⟩, hw, lw⟩ := ht
      have la := la.mono fun _ h => arctanDefined_inv h
      have a0 := za.mono fun _ h => (PowerCalc.complexWith E).ne_of_closed_neg_one h
      have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (one_add_sq_ne h.2)
      have w0 := lw.mono fun _ h => h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a0 a1 w0
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a0 a1 w0
        apply dw v <;> assumption
      have Nw := Filter.not_eventually.2 (by apply nw t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨(ha.and a0).mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_inv_sq Da Na a0).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dw Nw).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule79_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (rule79_differentiable_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E) (.lnOffLog E)
        (readsDerivative_complex (by simp [rule79_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule79_nonconstant, rule79_differentiable, rule79, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, da⟩, ⟨-, _na⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hk, ⟨ha, za⟩, la⟩, hw, lw⟩ := ht
      have la := la.mono fun _ h => arctanDefined_inv_offLog h
      have a0 := za.mono fun _ h => (Laws.offLog E).pow.ne_of_closed_neg_one h
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := a0.self_of_nhds
      have s4 := hw.self_of_nhds
      have s5 := lw.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v ha a0 la hk hw lw => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog la.self_of_nhds (DifferentiableAt.fun_inv (by apply da v <;> assumption) a0.self_of_nhds)⟩,
        ⟨t, by tauto⟩, fun v hw lw hk ha a0 la => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lw.self_of_nhds (by apply dw v <;> assumption)⟩

end OSR.Rubi.S5_3_7
