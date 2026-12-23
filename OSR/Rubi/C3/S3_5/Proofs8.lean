module

public import OSR.Rubi.C3.S3_5.Proofs3
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: rules for `ln(u)` over ℂ, off the branch cut (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi.S3_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule31` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule31_nonconstant : CRule := {rule31 with
  id := rule31.id ++ "_nonconstant"
  conditions := rule31.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.fn "u" (.args [.var "x"])) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

noncomputable def rule31_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule31_nonconstant_v2fractional_complex : CRule.HoldsFX rule31_nonconstant.heads
    rule31_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule31_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule31_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule31_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule31_nonconstant, rule31, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨hu, lu⟩ := ht
      have u0 := lu.mono fun _ h => h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u0] with v hu u0
        exact du v hu u0
      have Nu := Filter.not_eventually.2 (nu t hu u0)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Du Nu).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule31_nonconstant.heads]) hE).offLog
      refine antiderivRecHoldsF_conditions (rule31_differentiable_reduction (Laws.offLog E) (Toolkit.LogCalc.offLog E) (.lnOffLog E)
        (readsDerivative_complex (by simp [rule31_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule31_nonconstant, rule31_differentiable, rule31, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨hu, lu⟩ := ht
      exact ⟨⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u0 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lu.self_of_nhds (du v hu u0)⟩

/-- `rule34` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule34_nonconstant : CRule := {rule34 with
  id := rule34.id ++ "_nonconstant"
  conditions := rule34.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.fn "u" (.args [.var "x"])) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

noncomputable def rule34_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule34_nonconstant_v2fractional_complex : CRule.HoldsFX rule34_nonconstant.heads
    rule34_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule34_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule34_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule34_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule34_nonconstant, rule34, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨c0, c1, c2, ⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      have u0 := lu.mono fun _ h => h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u0] with v hu u0
        exact du v hu u0
      have Nu := Filter.not_eventually.2 (nu t hu u0)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Du Nu).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule34_nonconstant.heads]) hE).offLog
      refine antiderivRecHoldsF_conditions (rule34_differentiable_reduction (Laws.offLog E) (Toolkit.LogCalc.offLog E) (.lnOffLog E)
        (readsDerivative_complex (by simp [rule34_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule34_nonconstant, rule34_differentiable, rule34, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨c0, c1, c2, ⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      exact ⟨c0, c1, c2, ⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u0 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lu.self_of_nhds (du v hu u0)⟩

/-- `rule39` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule39_nonconstant : CRule := {rule39 with
  id := rule39.id ++ "_nonconstant"
  conditions := rule39.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1)))),
      ((.fn "w" (.args [.var "x"])), (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1))))]
  offCutComplex := [(.fn "v" (.args [.var "x"])), (.fn "w" (.args [.var "x"]))]}

noncomputable def rule39_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule39_nonconstant_v2fractional_complex : CRule.HoldsFX rule39_nonconstant.heads
    rule39_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule39_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule39_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule39_nonconstant.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule39_nonconstant, rule39, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, dv⟩, ⟨-, nv⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hv, lv⟩, hw, lw⟩ := ht
      have v0 := lv.mono fun _ h => h
      have w0 := lw.mono fun _ h => h
      have Dv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 v0, eventually_eventually_nhds.2 w0] with v hv hw v0 w0
        exact dv v hv hw v0 w0
      have Nv := Filter.not_eventually.2 (nv t hv hw v0 w0)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 v0, eventually_eventually_nhds.2 w0] with v hw hv v0 w0
        exact dw v hw hv hw v0 w0
      have Nw := Filter.not_eventually.2 (nw t hw hv hw v0 w0)
      rcases he with rfl | rfl
      · exact ⟨hv.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dv Nv).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Dw Nw).congr fun v => by
            simp [evalF, evalArgsF, PowerExt.complexWith, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule39_nonconstant.heads]) hE).offLog
      refine antiderivRecHoldsF_conditions (rule39_differentiable_reduction (Laws.offLog E) (Toolkit.LogCalc.offLog E) (.lnOffLog E)
        (readsDerivative_complex (by simp [rule39_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule39_nonconstant, rule39_differentiable, rule39, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedSomewhere, dd _] at hc ht ⊢
      obtain ⟨⟨-, dv⟩, ⟨-, _nv⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hv, lv⟩, hw, lw⟩ := ht
      exact ⟨⟨⟨t, ⟨hv.self_of_nhds, lv.self_of_nhds⟩, ⟨hw.self_of_nhds, lw.self_of_nhds⟩⟩, fun v hv lv hw lw => by
          have v0 := lv.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lv.self_of_nhds (dv v hv hw v0 w0)⟩,
        ⟨t, ⟨hw.self_of_nhds, lw.self_of_nhds⟩, ⟨hv.self_of_nhds, lv.self_of_nhds⟩⟩, fun v hw lw hv lv => by
          have v0 := lv.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_offLog lw.self_of_nhds (dw v hw hv hw v0 w0)⟩

/-- `rule36` over ℂ where the inner function is differentiable.  No point is left out: `u^(a x)` has a
value on the cut only where `a x` is an integer, and `u` is then off the cut around the point, so at the
point too. -/
def rule36_differentiable_function : CRule := {rule36 with
  id := rule36.id ++ "_differentiable_function"
  conditions := rule36.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩]
    [((.fn "u" (.args [.var "x"])), (.pow (.fn "u" (.args [.var "x"])) (.int (-1))))]}

noncomputable def rule36_differentiable_function.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule36_differentiable_function_v2fractional_complex :
    CRule.HoldsFX rule36_differentiable_function.heads rule36_differentiable_function .complex :=
  ⟨by simp [Supported, rule36_differentiable_function.heads, Heads.derivative, Heads.differentiable],
    fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule36_differentiable_function.heads]) hE
      have h := antiderivRecHoldsF_offCut (x := "x") (F := rule36_differentiable_function.body)
        (G := rule36_differentiable_function.result) (ints := rule36_differentiable_function.integrals)
        (cs := rule36_differentiable_function.conditions) (es := [.fn "u" (.args [.var "x"])])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (antiderivRecHoldsF_conditions (rule36_differentiable_reduction (Laws.offLog E).pow
          (Toolkit.LogCalc.offLog E) (.lnOffLog E) (fun u p hu => ⟨.inl hu, Complex.cpow_def_of_ne_zero
            (Complex.slitPlane_ne_zero hu) p⟩) Complex.hasDerivAt_exp
          (readsDerivative_complex (by simp [rule36_differentiable_function.heads]) hE).offLog dd.offLog)
          fun env hc t ht => by
            simp [rule36_differentiable_function, rule36_differentiable, rule36, onFunctions, CondF,
              DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
              DefinedSomewhere, dd.offLog _] at hc ht ⊢
            obtain ⟨c0, -, du⟩ := hc
            obtain ⟨-, hu, lu⟩ := ht
            exact ⟨c0, ⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu =>
              differentiableAt_ln_offLog lu.self_of_nhds
                (du v hu (lu.mono fun _ h => Complex.slitPlane_ne_zero h))⟩)
      intro env hc t ht
      have hcut : ∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" v) (cutAway rule36_differentiable_function.body
            [.fn "u" (.args [.var "x"])]) := by
        have hc' := hc
        have ht' := ht
        simp [rule36_differentiable_function, rule36, onFunctions, CondF, DefinedF, DefinedArgsF, evalF,
          evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, dd _] at hc' ht'
        obtain ⟨c0, -, du⟩ := hc'
        obtain ⟨⟨-, hp⟩, hu, h0⟩ := ht'
        have hint : ∀ᶠ v in 𝓝[≠] t, ¬∃ k : ℤ, env "a" * v = k :=
          eventually_mul_ne_int c0 t
        have hs : ∀ᶠ v in 𝓝[≠] t, (Interp.complex.withExt E).ext.fn "u" [v] ∈ Complex.slitPlane := by
          filter_upwards [hint, nhdsWithin_le_nhds hp] with v h1 h2
          exact h2.resolve_right fun h => h1 h.2
        have hD : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
          filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 h0] with v hu h0
          exact du v hu h0
        have hst := mem_slitPlane_of_punctured hD h0.self_of_nhds hs
        filter_upwards [ht, hu, hD.self_of_nhds.continuousAt.eventually
          (Complex.isOpen_slitPlane.mem_nhds hst)] with v h1 h2 h3
        refine (definedF_cutAway_complex _ _).2 ⟨h1, fun e he => ?_⟩
        obtain rfl := List.mem_singleton.1 he
        exact ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF] using h2, by
          simp only [evalF, evalArgsF, Function.update_self]; exact h3⟩
      have h' := h env hc t hcut
      rwa [evalF_cutAway] at h'⟩

end

end OSR.Rubi.S3_5
