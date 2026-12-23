module

public import OSR.Rubi.C5.S5_3_7.Proofs5
public import OSR.Rubi.C5.S5_3_7.Proofs6
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: rules for `arctan(u)` over ℂ, off the branch cut (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi.S5_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule69` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule69_nonconstant : CRule := {rule69 with
  id := rule69.id ++ "_nonconstant"
  conditions := rule69.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))]}

noncomputable def rule69_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule69_nonconstant_v2fractional_complex : CRule.HoldsFX rule69_nonconstant.heads
    rule69_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule69_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule69_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule69_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule69_nonconstant, rule69, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨hu, lu⟩ := ht
      have u1 := lu.mono fun _ h => one_add_sq_ne h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u1] with v hu u1
        exact du v hu u1
      have Nu := Filter.not_eventually.2 (nu t hu u1)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_sq Du Nu).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule69_nonconstant.heads]) hE).offLog
      refine antiderivRecHoldsF_conditions (rule69_differentiable_reduction (Laws.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E)
        (readsDerivative_complex (by simp [rule69_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule69_nonconstant, rule69_differentiable, rule69, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨hu, lu⟩ := ht
      exact ⟨⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u1 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog lu.self_of_nhds (du v hu u1)⟩

/-- `rule70` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule70_nonconstant : CRule := {rule70 with
  id := rule70.id ++ "_nonconstant"
  conditions := rule70.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "u" (.args [.var "x"])) (.int (-1))) (.int 2)))]}

noncomputable def rule70_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule70_nonconstant_v2fractional_complex : CRule.HoldsFX rule70_nonconstant.heads
    rule70_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule70_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule70_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule70_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule70_nonconstant, rule70, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨⟨hu, zu⟩, lu⟩ := ht
      have lu := lu.mono fun _ h => arctanDefined_inv h
      have u0 := zu.mono fun _ h => (PowerCalc.complexWith E).ne_of_closed_neg_one h
      have u1 := (u0.and lu).mono fun _ h => one_add_sq_ne_of_inv h.1 (one_add_sq_ne h.2)
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u0, eventually_eventually_nhds.2 u1] with v hu u0 u1
        exact du v hu u0 u1
      have Nu := Filter.not_eventually.2 (nu t hu u0 u1)
      subst he
      exact ⟨(hu.and u0).mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_inv_sq Du Nu u0).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule70_nonconstant.heads]) hE).offLog
      refine antiderivRecHoldsF_conditions (rule70_differentiable_reduction (Laws.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E)
        (readsDerivative_complex (by simp [rule70_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule70_nonconstant, rule70_differentiable, rule70, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨⟨hu, zu⟩, lu⟩ := ht
      have lu := lu.mono fun _ h => arctanDefined_inv_offLog h
      have u0 := zu.mono fun _ h => (Laws.offLog E).pow.ne_of_closed_neg_one h
      exact ⟨⟨t, ⟨hu.self_of_nhds, u0.self_of_nhds⟩, lu.self_of_nhds⟩, fun v hu u0 lu => by
          have u1 := (u0.and lu).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          exact differentiableAt_arctan_offLog lu.self_of_nhds
            ((du v hu u0 u1).fun_inv u0.self_of_nhds)⟩

/-- `rule71` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule71_nonconstant : CRule := {rule71 with
  id := rule71.id ++ "_nonconstant"
  conditions := rule71.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))]}

noncomputable def rule71_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule71_nonconstant_v2fractional_complex : CRule.HoldsFX rule71_nonconstant.heads
    rule71_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule71_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule71_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule71_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule71_nonconstant, rule71, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨c0, c1, c2, c3, ⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      have u1 := lu.mono fun _ h => one_add_sq_ne h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u1] with v hu u1
        exact du v hu u1
      have Nu := Filter.not_eventually.2 (nu t hu u1)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_sq Du Nu).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule71_nonconstant.heads]) hE).offLog
      refine antiderivRecHoldsF_conditions (rule71_differentiable_reduction (Laws.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E)
        (readsDerivative_complex (by simp [rule71_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule71_nonconstant, rule71_differentiable, rule71, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨c0, c1, c2, c3, ⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      exact ⟨c0, c1, c2, c3, ⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u1 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog lu.self_of_nhds (du v hu u1)⟩

/-- `rule72` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule72_nonconstant : CRule := {rule72 with
  id := rule72.id ++ "_nonconstant"
  conditions := rule72.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "u" (.args [.var "x"])) (.int (-1))) (.int 2)))]}

noncomputable def rule72_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule72_nonconstant_v2fractional_complex : CRule.HoldsFX rule72_nonconstant.heads
    rule72_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule72_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule72_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule72_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule72_nonconstant, rule72, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨c0, c1, c2, c3, ⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨-, ⟨hu, zu⟩, lu⟩ := ht
      have lu := lu.mono fun _ h => arctanDefined_inv h
      have u0 := zu.mono fun _ h => (PowerCalc.complexWith E).ne_of_closed_neg_one h
      have u1 := (u0.and lu).mono fun _ h => one_add_sq_ne_of_inv h.1 (one_add_sq_ne h.2)
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u0, eventually_eventually_nhds.2 u1] with v hu u0 u1
        exact du v hu u0 u1
      have Nu := Filter.not_eventually.2 (nu t hu u0 u1)
      subst he
      exact ⟨(hu.and u0).mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_inv_sq Du Nu u0).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule72_nonconstant.heads]) hE).offLog
      refine antiderivRecHoldsF_conditions (rule72_differentiable_reduction (Laws.offLog E) (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E)
        (readsDerivative_complex (by simp [rule72_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule72_nonconstant, rule72_differentiable, rule72, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨c0, c1, c2, c3, ⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨-, ⟨hu, zu⟩, lu⟩ := ht
      have lu := lu.mono fun _ h => arctanDefined_inv_offLog h
      have u0 := zu.mono fun _ h => (Laws.offLog E).pow.ne_of_closed_neg_one h
      exact ⟨c0, c1, c2, c3, ⟨t, ⟨hu.self_of_nhds, u0.self_of_nhds⟩, lu.self_of_nhds⟩, fun v hu u0 lu => by
          have u1 := (u0.and lu).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          exact differentiableAt_arctan_offLog lu.self_of_nhds
            ((du v hu u0 u1).fun_inv u0.self_of_nhds)⟩

/-- `rule73` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule73_nonconstant : CRule := {rule73 with
  id := rule73.id ++ "_nonconstant"
  conditions := rule73.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))]}

noncomputable def rule73_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule73_nonconstant_v2fractional_complex : CRule.HoldsFX rule73_nonconstant.heads
    rule73_nonconstant .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule73_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule73_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule73_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule73_nonconstant, rule73, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨c0, ⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      have u1 := lu.mono fun _ h => one_add_sq_ne h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u1] with v hu u1
        exact du v hu u1
      have Nu := Filter.not_eventually.2 (nu t hu u1)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_sq Du Nu).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule73_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (rule73_differentiable_reduction (Laws.offLog E).pow (Toolkit.ArctanCalc.offLog E) (.arctanOffLog E)
        (readsDerivative_complex (by simp [rule73_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule73_nonconstant, rule73_differentiable, rule73, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨c0, ⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      exact ⟨c0, ⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u1 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog lu.self_of_nhds (du v hu u1)⟩

/-- `rule76` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule76_nonconstant : CRule := {rule76 with
  id := rule76.id ++ "_nonconstant"
  conditions := rule76.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1)))),
      ((.fn "w" (.args [.var "x"])), (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rule76_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule76_nonconstant_v2fractional_complex : CRule.HoldsFX rule76_nonconstant.heads
    rule76_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule76_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule76_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule76_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule76_nonconstant, rule76, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, dv⟩, ⟨-, nv⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hv, lv⟩, hw, lw⟩ := ht
      have v1 := lv.mono fun _ h => one_add_sq_ne h
      have w0 := lw.mono fun _ h => h
      have Dv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 v1, eventually_eventually_nhds.2 w0] with v hv hw v1 w0
        exact dv v hv hw v1 w0
      have Nv := Filter.not_eventually.2 (nv t hv hw v1 w0)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 v1, eventually_eventually_nhds.2 w0] with v hw hv v1 w0
        exact dw v hw hv hw v1 w0
      have Nw := Filter.not_eventually.2 (nw t hw hv hw v1 w0)
      rcases he with rfl | rfl
      · exact ⟨hv.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_sq Dv Nv).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dw Nw).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule76_nonconstant.heads]) hE).offLog
      refine antiderivRecHoldsF_conditions (rule76_differentiable_reduction (Laws.offLog E) (Toolkit.ArctanCalc.offLog E) (Toolkit.LogCalc.offLog E) (.arctanOffLog E) (.lnOffLog E)
        (readsDerivative_complex (by simp [rule76_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule76_nonconstant, rule76_differentiable, rule76, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, dv⟩, ⟨-, _nv⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hv, lv⟩, hw, lw⟩ := ht
      exact ⟨⟨⟨t, ⟨hv.self_of_nhds, lv.self_of_nhds⟩, ⟨hw.self_of_nhds, lw.self_of_nhds⟩⟩, fun v hv lv hw lw => by
          have v1 := lv.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog lv.self_of_nhds (dv v hv hw v1 w0)⟩,
        ⟨t, ⟨hw.self_of_nhds, lw.self_of_nhds⟩, ⟨hv.self_of_nhds, lv.self_of_nhds⟩⟩, fun v hw lw hv lv => by
          have v1 := lv.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lw.self_of_nhds (dw v hw hv hw v1 w0)⟩

/-- `rule77` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule77_nonconstant : CRule := {rule77 with
  id := rule77.id ++ "_nonconstant"
  conditions := rule77.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1)))),
      ((.fn "w" (.args [.var "x"])), (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "v" (.args [.var "x"])) (.int (-1))) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rule77_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule77_nonconstant_v2fractional_complex : CRule.HoldsFX rule77_nonconstant.heads
    rule77_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule77_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule77_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule77_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule77_nonconstant, rule77, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, dv⟩, ⟨-, nv⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨⟨hv, zv⟩, lv⟩, hw, lw⟩ := ht
      have lv := lv.mono fun _ h => arctanDefined_inv h
      have v0 := zv.mono fun _ h => (PowerCalc.complexWith E).ne_of_closed_neg_one h
      have v1 := (v0.and lv).mono fun _ h => one_add_sq_ne_of_inv h.1 (one_add_sq_ne h.2)
      have w0 := lw.mono fun _ h => h
      have Dv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 v0, eventually_eventually_nhds.2 v1, eventually_eventually_nhds.2 w0] with v hv hw v0 v1 w0
        exact dv v hv hw v0 v1 w0
      have Nv := Filter.not_eventually.2 (nv t hv hw v0 v1 w0)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 v0, eventually_eventually_nhds.2 v1, eventually_eventually_nhds.2 w0] with v hw hv v0 v1 w0
        exact dw v hw hv hw v0 v1 w0
      have Nw := Filter.not_eventually.2 (nw t hw hv hw v0 v1 w0)
      rcases he with rfl | rfl
      · exact ⟨(hv.and v0).mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.one_add_inv_sq Dv Nv v0).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dw Nw).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule77_nonconstant.heads]) hE).offLog
      refine antiderivRecHoldsF_conditions (rule77_differentiable_reduction (Laws.offLog E) (Toolkit.ArctanCalc.offLog E) (Toolkit.LogCalc.offLog E) (.arctanOffLog E) (.lnOffLog E)
        (readsDerivative_complex (by simp [rule77_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule77_nonconstant, rule77_differentiable, rule77, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, dv⟩, ⟨-, _nv⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨⟨hv, zv⟩, lv⟩, hw, lw⟩ := ht
      have lv := lv.mono fun _ h => arctanDefined_inv_offLog h
      have v0 := zv.mono fun _ h => (Laws.offLog E).pow.ne_of_closed_neg_one h
      exact ⟨⟨⟨t, ⟨⟨hv.self_of_nhds, v0.self_of_nhds⟩, lv.self_of_nhds⟩, ⟨hw.self_of_nhds, lw.self_of_nhds⟩⟩, fun v hv v0 lv hw lw => by
          have v1 := (v0.and lv).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_offLog lv.self_of_nhds
            ((dv v hv hw v0 v1 w0).fun_inv v0.self_of_nhds)⟩,
        ⟨t, ⟨hw.self_of_nhds, lw.self_of_nhds⟩, ⟨⟨hv.self_of_nhds, v0.self_of_nhds⟩, lv.self_of_nhds⟩⟩, fun v hw lw hv v0 lv => by
          have v1 := (v0.and lv).mono fun _ h => one_add_sq_ne_of_inv h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lw.self_of_nhds (dw v hw hv hw v0 v1 w0)⟩

end

end OSR.Rubi.S5_3_7
