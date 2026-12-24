module

public import OSR.Rubi.C4.S4_1_2_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule31_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule31.conditions rule31.body F'
      [((.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule31.conditions F' rule31.result rule31.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule31] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨j, rfl⟩, q1, q2⟩ := hc
  obtain ⟨⟨h1, h2⟩, d1, h3⟩ := hF
  have s0 := L.fn.csc_ne _ d1
  have n0 := L.pow.ne_zero _ _ hz
  have a0 := L.pow.ne_zero _ _ h2
  have D := FnDeriv.csc L.fn d1 rfl
  have e1 : a + b * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (b + a * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have b0 : b + a * (I.fn .csc (e + f * x)) ≠ 0 := fun h => a0 (by rw [e1, h, mul_zero])
  have b1 := L.pow.int_defined _ j b0
  have h4 := L.pow.defined_of_eq j hz (add_comm (j : 𝕜) p)
  have h5 := L.pow.pow_eq j n0 (add_comm (j : 𝕜) p)
  have u4 := L.alg.ne_zero _ _ h4
  have u5 := L.alg.ne_zero _ _ hz
  have s1 := zpow_ne_zero j s0
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    ring
  · rw [h5, L.pow.pow_int, L.pow.pow_int, e1, mul_zpow]
    have e2 : (I.fn .csc (e + f * x)) ^ j = ((I.sin (e + f * x)) ^ j)⁻¹ := by rw
      [L.fn.csc_eq, inv_zpow]
    rw [e2]
    field_simp

theorem rule31_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule31.conditions rule31.body rule31.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule31] at hc'
  simp only [rule31, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule31] at hv ⊢
      try grind,
      ((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule31] at hv
      grind)).const_add (0)).congr fun v => by
      slope_values [rule31]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule31.heads]) rule31_cut (.inl rfl)
    fun E => rule31_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule31]))

theorem rule37_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule37.conditions rule37.body F'
      [((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule37.conditions F' rule37.result rule37.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule37] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨j, rfl⟩, q1, q2⟩ := hc
  obtain ⟨⟨⟨d1, h1⟩, h2⟩, d2, h3⟩ := hF
  have s0 := L.fn.csc_ne _ d1
  have n0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have a0 := L.pow.ne_zero _ _ h3
  have D := FnDeriv.csc L.fn d1 rfl
  have e1 : d + c * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (c + d * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have b0 : d + c * (I.sin (e + f * x)) ≠ 0 := e1 ▸ mul_ne_zero s0 a0
  have b1 := L.pow.int_defined _ j b0
  have h4 := L.pow.defined_of_eq j hz (add_comm (j : 𝕜) p)
  have h5 := L.pow.pow_eq j s0 (add_comm (j : 𝕜) p)
  have u4 := L.alg.ne_zero _ _ h4
  have u5 := L.alg.ne_zero _ _ hz
  have s1 := zpow_ne_zero j s0
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    ring
  · rw [h5, L.pow.pow_int, L.pow.pow_int, e1, mul_zpow]
    field_simp

theorem rule37_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule37.conditions rule37.body rule37.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule37] at hc'
  simp only [rule37, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule37] at hv ⊢
      try grind,
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule37]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule37.heads]) rule37_cut (.inl rfl)
    fun E => rule37_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule37]))

theorem rule38_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule38.conditions rule38.body F'
      [((.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x"))))), (.var "m")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .csc
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule38.conditions F' rule38.result rule38.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule38] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨⟨⟨d1, h1⟩, h2⟩, d2, h3⟩ := hF
  have s0 := L.fn.csc_ne _ d1
  have n0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have a0 := L.pow.ne_zero _ _ h2
  have b0 := L.pow.ne_zero _ _ z2
  have D := FnDeriv.csc L.fn d1 rfl
  obtain ⟨h4, e4⟩ := L.alg.combo L.pow 1 (-1) 0 (p + -1 * m) h1 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  have l := product_slope m a0 n0 (z := b + a * (I.fn .csc (e + f * x))) (by
      rw [L.fn.csc_eq]
      field_simp
      ring)
    (u' := b * ((I.cos (e + f * x)) * f)) (v' := -((I.fn .csc (e + f * x)) *
      (I.fn .cot (e + f * x))) * f) (z' := a * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [e4]
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one]
  field_simp

theorem rule38_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule38.conditions rule38.body rule38.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule38] at hc'
  simp only [rule38, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule38] at hv ⊢
      try grind,
      (((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule38] at hv
      grind)).const_mul (c := (env "g")) (by grind)).const_add (0)).congr fun v => by
      slope_values [rule38]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule38] at hv ⊢
      try grind,
      (((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule38] at hv
      grind)).const_mul (c := (env "a")) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule38]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule38.heads]) rule38_cut (.inl rfl)
    fun E => rule38_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule38]))

end OSR.Rubi.S4_1_2_3
