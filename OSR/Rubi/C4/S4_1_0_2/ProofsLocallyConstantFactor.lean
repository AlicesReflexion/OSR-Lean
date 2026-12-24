module

public import OSR.Rubi.C4.S4_1_0_2.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.0.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_0_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule27_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule27.conditions rule27.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.pow (.int 2) (.int (-1)))), ((.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule27.conditions F' rule27.result rule27.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule27] at hc hF hz ⊢
  generalize env "b" = b, env "e" = e, env "f" = f at *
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
  have i := inv_mul_cancel₀ s1
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [L.fn.sec_eq, inv_inv]
  linear_combination I.root (b * (I.tan (e + f * x))) 2 * rc + I.root (I.cos (e + f * x)) 2 ^ 2 *
      I.root (b * (I.tan (e + f * x))) 2 * i

theorem rule27_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule27.conditions rule27.body rule27.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule27] at hc'
  simp only [rule27, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule27] at hv ⊢
      try grind,
      ((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule27]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule27] at hv ⊢
      try grind,
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule27]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule27.heads]) rule27_cut (.inl rfl)
    fun E => rule27_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule27]))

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
  generalize env "b" = b, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1 at *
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
  have h3 := hF.2.2
  refine ⟨by grind, by grind, by linear_combination -l, ?_⟩
  rw [L.fn.sec_eq]
  field_simp
  linear_combination -rc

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

theorem rule28_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule28.conditions rule28.body F'
      [((.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x"))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule28.conditions F' rule28.result rule28.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule28] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨j, hj⟩, q1, q2, q3⟩ := hc
  obtain ⟨⟨d1, h1⟩, d2, h2⟩ := hF
  have c0 := L.fn.sec_ne _ d1
  have s0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hz)
  have T0 : (I.tan (e + f * x)) ≠ 0 := by
    rw [L.fn.tan_eq]
    exact mul_ne_zero s0 (inv_ne_zero c0)
  have dt := L.fn.tan_of _ c0
  have DT := FnDeriv.tan L.fn dt rfl
  have DS := FnDeriv.sec L.fn d1 rfl
  have n0 : (I.fn .sec (e + f * x)) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero c0
  obtain ⟨h3, e3⟩ := L.alg.combo L.pow (-1) 0 j n h1 h1 (by push_cast; linear_combination hj)
  have u1 := L.alg.ne_zero _ _ h3
  have u2 := L.alg.ne_zero _ _ h1
  have u3 := L.alg.ne_zero _ _ hz
  have a1 := L.pow.int_defined a j q2
  have a2 := L.pow.int_defined _ j c0
  rw [← hj] at a1 a2
  have a3 := L.alg.ne_zero _ _ a2
  have e4 : P.pow (a * (I.fn .sec (e + f * x))) n * P.pow (a * (I.fn .sec (e + f * x))) m = P.pow a
      (m + n) * (P.pow (I.cos (e + f * x)) (m + n))⁻¹ := by
    have e5 : (a * (I.fn .sec (e + f * x))) ^ j = a ^ j * ((I.cos (e + f * x)) ^ j)⁻¹ := by
      rw [L.fn.sec_eq, mul_zpow, inv_zpow]
    rw [e3, hj, L.pow.pow_int, L.pow.pow_int, e5]
    simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
    field_simp
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [L.fn.tan_eq, L.fn.sec_eq]
    field_simp
    ring
  · field_simp
    field_simp at e4
    linear_combination -P.pow (b * (I.tan (e + f * x))) n * e4

theorem rule28_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule28.conditions rule28.body rule28.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule28] at hc'
  simp only [rule28, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule28] at hv ⊢
      try grind,
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "b")) (by grind)).const_add (0)).congr fun v => by
      slope_values [rule28]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule28.heads]) rule28_cut (.inl rfl)
    fun E => rule28_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule28]))

end OSR.Rubi.S4_1_0_2
