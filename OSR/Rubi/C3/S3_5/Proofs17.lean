module

public import OSR.Rubi.C3.S3_5.Proofs16
public import OSR.Rubi.C3.S3_5.Proofs8
public import OSR.Rubi.C3.S3_5.Stated6

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: integration by parts with a function that is not constant, over ℂ -/

namespace OSR.Rubi.S3_5
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule35` over ℂ, off the branch cut. -/
theorem rule35_nonconstant_v2fractional_complex : rule35_nonconstant.HoldsFX rule35_nonconstant.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule35_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule35_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule35_nonconstant.heads]) hE
      have K := PowerCalc.complexWith E
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule35_nonconstant, rule35, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨c1, c2, ⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨⟨h_u, z_u⟩, h_Q⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(Interp.complex.withExt E).ext.fn "u" [v] = 0 := z_u
      have y_Q := h_Q.mono fun v h => h.elim id (K.ne_zero _ _)
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u, eventually_eventually_nhds.2 y_Q] with v a0 a1 a2
        apply d_u <;> assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
        (Varies.of_nonconstant D_u N_u).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule35_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (rule35_differentiable_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (.lnOffLog E) 
        (readsDerivative_complex (by simp [rule35_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule35_nonconstant, rule35_differentiable, rule35, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, (Laws.offLog E).pow.pow_neg_one, (Laws.offLog E).pow.pow_two] at hc ht ⊢
      obtain ⟨c1, c2, ⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨⟨h_u, z_u⟩, h_Q⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (offLog E).lnDefined ((offLog E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(offLog E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (Toolkit.LogCalc.offLog E).ln_ne _ h
      have h_Q' := h_Q.mono fun v h => h.elim id ((Laws.offLog E).pow.ne_zero _ _)
      have hs := (h_u).and (z_u.and (h_Q'))
      have hs := hs.self_of_nhds
      exact ⟨c1, c2, ⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_offLog (Filter.Eventually.self_of_nhds
            (p := fun x => (offLog E).lnDefined ((offLog E).ext.fn "u" [x])) (by assumption)) ?_
          apply d_u <;> first | assumption | exact ne _ _ (by assumption)⟩

/-- `rule37` over ℂ, off the branch cut. -/
theorem rule37_nonconstant_v2fractional_complex : rule37_nonconstant.HoldsFX rule37_nonconstant.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule37_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule37_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule37_nonconstant.heads]) hE
      have K := PowerCalc.complexWith E
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule37_nonconstant, rule37, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(Interp.complex.withExt E).ext.fn "u" [v] = 0 := z_u
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u] with v a0 a1 a2
        apply d_u <;> assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
        (Varies.of_nonconstant D_u N_u).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule37_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (rule37_differentiable_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (.lnOffLog E) 
        (readsDerivative_complex (by simp [rule37_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule37_nonconstant, rule37_differentiable, rule37, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, (Laws.offLog E).pow.pow_neg_one, (Laws.offLog E).pow.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (offLog E).lnDefined ((offLog E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(offLog E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (Toolkit.LogCalc.offLog E).ln_ne _ h
      have hs := (h_v).and (h_u.and (z_u))
      have hs := hs.self_of_nhds
      exact ⟨⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_offLog (Filter.Eventually.self_of_nhds
            (p := fun x => (offLog E).lnDefined ((offLog E).ext.fn "u" [x])) (by assumption)) ?_
          apply d_u <;> first | assumption | exact ne _ _ (by assumption)⟩

/-- `rule38` over ℂ, off the branch cut. -/
theorem rule38_nonconstant_v2fractional_complex : rule38_nonconstant.HoldsFX rule38_nonconstant.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule38_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule38_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule38_nonconstant.heads]) hE
      have K := PowerCalc.complexWith E
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule38_nonconstant, rule38, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(Interp.complex.withExt E).ext.fn "u" [v] = 0 := z_u
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u] with v a0 a1 a2
        apply d_u; assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
        (Varies.of_nonconstant D_u N_u).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule38_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (rule38_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (readsDerivative_complex (by simp [rule38_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule38_nonconstant, rule38, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, (Laws.offLog E).pow.pow_neg_one, (Laws.offLog E).pow.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      exact ⟨⟨t, h_u.self_of_nhds⟩, d_u⟩

/-- `listRule41` over ℂ, off the branch cut. -/
theorem listRule41_nonconstant_v2fractional_complex : listRule41_nonconstant.HoldsFX listRule41_nonconstant.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule41_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [listRule41_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [listRule41_nonconstant.heads]) hE
      have K := PowerCalc.complexWith E
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [listRule41_nonconstant, listRule41, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(Interp.complex.withExt E).ext.fn "u" [v] = 0 := z_u
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u] with v a0 a1 a2
        apply d_u <;> assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
        (Varies.of_nonconstant D_u N_u).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [listRule41_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (listRule41_differentiable_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (.lnOffLog E) 
        (readsDerivative_complex (by simp [listRule41_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [listRule41_nonconstant, listRule41_differentiable, listRule41, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, (Laws.offLog E).pow.pow_neg_one, (Laws.offLog E).pow.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (offLog E).lnDefined ((offLog E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(offLog E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (Toolkit.LogCalc.offLog E).ln_ne _ h
      have hs := (h_v).and (h_u.and (z_u))
      have hs := hs.self_of_nhds
      exact ⟨⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_offLog (Filter.Eventually.self_of_nhds
            (p := fun x => (offLog E).lnDefined ((offLog E).ext.fn "u" [x])) (by assumption)) ?_
          apply d_u <;> first | assumption | exact ne _ _ (by assumption)⟩

/-- `listRule42` over ℂ, off the branch cut. -/
theorem listRule42_nonconstant_v2fractional_complex : listRule42_nonconstant.HoldsFX listRule42_nonconstant.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule42_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [listRule42_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [listRule42_nonconstant.heads]) hE
      have K := PowerCalc.complexWith E
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [listRule42_nonconstant, listRule42, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(Interp.complex.withExt E).ext.fn "u" [v] = 0 := z_u
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u] with v a0 a1 a2
        apply d_u; assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
        (Varies.of_nonconstant D_u N_u).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [listRule42_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (listRule42_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (readsDerivative_complex (by simp [listRule42_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [listRule42_nonconstant, listRule42, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, (Laws.offLog E).pow.pow_neg_one, (Laws.offLog E).pow.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      exact ⟨⟨t, h_u.self_of_nhds⟩, d_u⟩

/-- `rule40` over ℂ, off the branch cuts. -/
theorem rule40_nonconstant_v2fractional_complex : rule40_nonconstant.HoldsFX rule40_nonconstant.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule40_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [rule40_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [rule40_nonconstant.heads]) hE
      have K := PowerCalc.complexWith E
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule40_nonconstant, rule40, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_v⟩, ⟨-, n_v⟩, ⟨-, d_w⟩, -, n_w⟩ := hc
      obtain ⟨⟨h_u, h_v, z_v⟩, h_w, z_w⟩ := ht
      have y_v : ∀ᶠ v in 𝓝 t, ¬(Interp.complex.withExt E).ext.fn "v" [v] = 0 := z_v
      have y_w : ∀ᶠ v in 𝓝 t, ¬(Interp.complex.withExt E).ext.fn "w" [v] = 0 := z_w
      have D_v : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 y_v, eventually_eventually_nhds.2 h_w, eventually_eventually_nhds.2 y_w] with v a0 a1 a2 a3 a4
        apply d_v <;> assumption
      have N_v := Filter.not_eventually.2 (by apply n_v t <;> assumption)
      have D_w : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 y_v, eventually_eventually_nhds.2 h_w, eventually_eventually_nhds.2 y_w] with v a0 a1 a2 a3 a4
        apply d_w <;> assumption
      have N_w := Filter.not_eventually.2 (by apply n_w t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨h_v.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant D_v N_v).congr fun v => by simp [evalF, evalArgsF]⟩
      · exact ⟨h_w.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant D_w N_w).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [rule40_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (rule40_differentiable_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (.lnOffLog E) (.lnOffLog E) 
        (readsDerivative_complex (by simp [rule40_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [rule40_nonconstant, rule40_differentiable, rule40, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, (Laws.offLog E).pow.pow_neg_one, (Laws.offLog E).pow.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_v⟩, ⟨-, n_v⟩, ⟨-, d_w⟩, -, n_w⟩ := hc
      obtain ⟨⟨h_u, h_v, z_v⟩, h_w, z_w⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (offLog E).lnDefined ((offLog E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(offLog E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (Toolkit.LogCalc.offLog E).ln_ne _ h
      have hs := (h_u).and (h_v.and (z_v.and (h_w.and (z_w))))
      have hs := hs.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_offLog (Filter.Eventually.self_of_nhds
            (p := fun x => (offLog E).lnDefined ((offLog E).ext.fn "v" [x])) (by assumption)) ?_
          apply d_v <;> first | assumption | exact ne _ _ (by assumption)⟩,
        ⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_offLog (Filter.Eventually.self_of_nhds
            (p := fun x => (offLog E).lnDefined ((offLog E).ext.fn "w" [x])) (by assumption)) ?_
          apply d_w <;> first | assumption | exact ne _ _ (by assumption)⟩

/-- `listRule43` over ℂ, off the branch cuts. -/
theorem listRule43_nonconstant_v2fractional_complex : listRule43_nonconstant.HoldsFX listRule43_nonconstant.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule43_nonconstant.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := readsDifferentiable_complex (by simp [listRule43_nonconstant.heads]) hE
      have dn := readsNonconstant_complex (by simp [listRule43_nonconstant.heads]) hE
      have K := PowerCalc.complexWith E
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [listRule43_nonconstant, listRule43, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_v⟩, ⟨-, n_v⟩, ⟨-, d_w⟩, -, n_w⟩ := hc
      obtain ⟨⟨h_u, h_v, z_v⟩, h_w, z_w⟩ := ht
      have y_v : ∀ᶠ v in 𝓝 t, ¬(Interp.complex.withExt E).ext.fn "v" [v] = 0 := z_v
      have y_w : ∀ᶠ v in 𝓝 t, ¬(Interp.complex.withExt E).ext.fn "w" [v] = 0 := z_w
      have D_v : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 y_v, eventually_eventually_nhds.2 h_w, eventually_eventually_nhds.2 y_w] with v a0 a1 a2 a3 a4
        apply d_v <;> assumption
      have N_v := Filter.not_eventually.2 (by apply n_v t <;> assumption)
      have D_w : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 y_v, eventually_eventually_nhds.2 h_w, eventually_eventually_nhds.2 y_w] with v a0 a1 a2 a3 a4
        apply d_w <;> assumption
      have N_w := Filter.not_eventually.2 (by apply n_w t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨h_v.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant D_v N_v).congr fun v => by simp [evalF, evalArgsF]⟩
      · exact ⟨h_w.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant D_w N_w).congr fun v => by simp [evalF, evalArgsF]⟩)
    fun E hE => by
      have dd := (readsDifferentiable_complex (by simp [listRule43_nonconstant.heads]) hE).offLog
      refine antiderivSharedHoldsF_conditions (listRule43_differentiable_by_parts (Laws.offLog E) (Toolkit.LogCalc.offLog E) (.lnOffLog E) (.lnOffLog E) 
        (readsDerivative_complex (by simp [listRule43_nonconstant.heads]) hE).offLog dd)
        fun env hc t ht => ?_
      simp [listRule43_nonconstant, listRule43_differentiable, listRule43, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs, Defined, DefinedArgs,
        DefinedSomewhere, dd _, (Laws.offLog E).pow.pow_neg_one, (Laws.offLog E).pow.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_v⟩, ⟨-, n_v⟩, ⟨-, d_w⟩, -, n_w⟩ := hc
      obtain ⟨⟨h_u, h_v, z_v⟩, h_w, z_w⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (offLog E).lnDefined ((offLog E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(offLog E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (Toolkit.LogCalc.offLog E).ln_ne _ h
      have hs := (h_u).and (h_v.and (z_v.and (h_w.and (z_w))))
      have hs := hs.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_offLog (Filter.Eventually.self_of_nhds
            (p := fun x => (offLog E).lnDefined ((offLog E).ext.fn "v" [x])) (by assumption)) ?_
          apply d_v <;> first | assumption | exact ne _ _ (by assumption)⟩,
        ⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_offLog (Filter.Eventually.self_of_nhds
            (p := fun x => (offLog E).lnDefined ((offLog E).ext.fn "w" [x])) (by assumption)) ?_
          apply d_w <;> first | assumption | exact ne _ _ (by assumption)⟩

end OSR.Rubi.S3_5
