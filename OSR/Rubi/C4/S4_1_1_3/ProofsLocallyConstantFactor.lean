module

public import OSR.Rubi.C4.S4_1_1_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule25_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule25.conditions rule25.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.pow (.int 2) (.int (-1)))), ((.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule25.conditions F' rule25.result rule25.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule25] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  have c0 := L.pow.ne_zero _ _ z1
  have s0 := L.pow.ne_zero _ _ z2
  have dc := L.root_of_half _ _ 1 z1 (by norm_num)
  have ds := L.root_of_half _ _ 1 z2 (by norm_num)
  have rc := L.root_sq _ dc
  have c1 := L.root_ne dc c0
  have s1 := L.root_ne ds s0
  have T0 : (I.tan (e + f * x)) ≠ 0 := by
    rw [L.fn.tan_eq]
    exact mul_ne_zero s0 (inv_ne_zero c0)
  have dt := L.fn.tan_of _ c0
  have DT := FnDeriv.tan L.fn dt rfl
  have TC : (I.sin (e + f * x)) = (I.cos (e + f * x)) * (I.tan (e + f * x)) := by
    rw [L.fn.tan_eq]
    field_simp
  have l := product_slope (2⁻¹ : 𝕜) c0 T0 TC
    (u' := -(I.sin (e + f * x)) * f) (v' := (1 + (I.tan (e + f * x)) ^ 2) * f)
      (z' := (I.cos (e + f * x)) * f)
    (by linear_combination f * (I.tan (e + f * x)) * TC)
  have h3 := hF.2
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  field_simp

theorem rule25_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule25.conditions rule25.body rule25.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule25] at hc'
  simp only [rule25, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule25] at hv ⊢
      try grind,
      ((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule25]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule25] at hv ⊢
      try grind,
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule25]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule25.heads]) rule25_cut (.inl rfl)
    fun E => rule25_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule25]))

theorem rule26_source_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr}
    (hB : Bases I P rule26_source.conditions rule26_source.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.pow (.int 2) (.int (-1)))), ((.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule26_source.conditions F' rule26_source.result
      rule26_source.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule26_source] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "osrIntegral1" =
      osrIntegral1 at *
  obtain ⟨q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  have c0 := L.pow.ne_zero _ _ z1
  have s0 := L.pow.ne_zero _ _ z2
  have dc := L.root_of_half _ _ 1 z1 (by norm_num)
  have ds := L.root_of_half _ _ 1 z2 (by norm_num)
  have rc := L.root_sq _ dc
  have c1 := L.root_ne dc c0
  have s1 := L.root_ne ds s0
  have T0 : (I.tan (e + f * x)) ≠ 0 := by
    rw [L.fn.tan_eq]
    exact mul_ne_zero s0 (inv_ne_zero c0)
  have dt := L.fn.tan_of _ c0
  have DT := FnDeriv.tan L.fn dt rfl
  have TC : (I.sin (e + f * x)) = (I.cos (e + f * x)) * (I.tan (e + f * x)) := by
    rw [L.fn.tan_eq]
    field_simp
  have l := product_slope (2⁻¹ : 𝕜) c0 T0 TC
    (u' := -(I.sin (e + f * x)) * f) (v' := (1 + (I.tan (e + f * x)) ^ 2) * f)
      (z' := (I.cos (e + f * x)) * f)
    (by linear_combination f * (I.tan (e + f * x)) * TC)
  have h3 := left_ne_zero_of_mul hF.2
  have h4 := right_ne_zero_of_mul hF.2
  refine ⟨by grind, by grind, by linear_combination -l, ?_⟩
  field_simp

theorem rule26_source_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E)
    "x"
    rule26_source.conditions rule26_source.body rule26_source.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule26_source] at hc'
  simp only [rule26_source, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule26_source] at hv ⊢
      try grind,
      ((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule26_source]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule26_source] at hv ⊢
      try grind,
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule26_source]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule26_source_v2fractional_complex : CRule.HoldsFX rule26_source.heads rule26_source
    .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule26_source.heads]) rule26_source_cut
      (.inl rfl)
    fun E => rule26_source_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [rule26_source]))

end OSR.Rubi.S4_1_1_3
