module

public import OSR.Rubi.C1.S1_3_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.3.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule3.conditions rule3.body F'
      [((.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "x"))), (.var "p")), ((.app2 .add (.app2 .mul (.int 3) (.var "a"))
        (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule3.conditions F' rule3.result rule3.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule3] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have dv00 : P.powDefined (((3 * a) + (((-1) * b) * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P (((3 * a) + (((-1) * b) * x))) (p)
      (P.pow (((3 * a) + (((-1) * b) * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have dv10 : P.powDefined (((3 * a) + ((2 * b) * x))) ((2 * p)) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerValue P (((3 * a) + ((2 * b) * x))) ((2 * p))
      (P.pow (((3 * a) + ((2 * b) * x))) ((2 * p))) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  have d2 := v10.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((a + (b * x)) + (d * (x) ^ 3)) = (1 * ((27 * a ^ 2))⁻¹) *
      (((3 * a) + (((-1) * b) * x))) * (((3 * a) + ((2 * b) * x))) ^ 2 := by
    first | done | linear_combination (norm := (field_simp; ring1)) (x ^ 3 * ((27 * a ^ 2))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P (((a + (b * x)) + (d * (x) ^ 3))) (p)
      (P.pow (((a + (b * x)) + (d * (x) ^ 3))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : (((b * 1) + (d * (3 * x ^ 2 * 1)))) * (((a + (b * x)) + (d * (x) ^ 3)))⁻¹ = (1) *
      (((((-1) * b) * 1)) * (((3 * a) + (((-1) * b) * x)))⁻¹) + (2) *
      ((((2 * b) * 1)) * (((3 * a) + ((2 * b) * x)))⁻¹) := slope_powers u0n v00n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * x)) + (d * (x) ^ 3)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((3 * a) + (((-1) * b) * x)) = v0b at *
    generalize ((3 * a) + ((2 * b) * x)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v1b ((2 * p)) = yv1 at *
    try generalize P.pow u0b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule3_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule3.conditions rule3.body rule3.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule3] at hc'
  simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule3] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := ((-1) * (env "b"))) (by grind)).const_add
        ((3 * (env "a")))).congr fun v => by
      slope_values [rule3]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule3] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (2 * (env "b"))) (by grind)).const_add
        ((3 * (env "a")))).congr fun v => by
      slope_values [rule3]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule3.heads]) rule3_cut (.inl rfl)
    fun E => rule3_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule3]))

theorem rule13_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule13.conditions rule13.body F'
      [((.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "x"))), (.var "p")), ((.app2 .add (.app2 .mul (.int 3) (.var "a"))
        (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule13.conditions F' rule13.result rule13.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule13] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p at *
  obtain ⟨q1, q2⟩ := hc
  have dv00 : P.powDefined (((3 * a) + (((-1) * b) * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P (((3 * a) + (((-1) * b) * x))) (p)
      (P.pow (((3 * a) + (((-1) * b) * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have dv10 : P.powDefined (((3 * a) + ((2 * b) * x))) ((2 * p)) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerValue P (((3 * a) + ((2 * b) * x))) ((2 * p))
      (P.pow (((3 * a) + ((2 * b) * x))) ((2 * p))) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  have d2 := v10.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((a + (b * x)) + (d * (x) ^ 3)) = (1 * ((27 * a ^ 2))⁻¹) *
      (((3 * a) + (((-1) * b) * x))) * (((3 * a) + ((2 * b) * x))) ^ 2 := by
    first | done | linear_combination (norm := (field_simp; ring1)) (x ^ 3 * ((27 * a ^ 2))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P (((a + (b * x)) + (d * (x) ^ 3))) (p)
      (P.pow (((a + (b * x)) + (d * (x) ^ 3))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : (((b * 1) + (d * (3 * x ^ 2 * 1)))) * (((a + (b * x)) + (d * (x) ^ 3)))⁻¹ = (1) *
      (((((-1) * b) * 1)) * (((3 * a) + (((-1) * b) * x)))⁻¹) + (2) *
      ((((2 * b) * 1)) * (((3 * a) + ((2 * b) * x)))⁻¹) := slope_powers u0n v00n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * x)) + (d * (x) ^ 3)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((3 * a) + (((-1) * b) * x)) = v0b at *
    generalize ((3 * a) + ((2 * b) * x)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v1b ((2 * p)) = yv1 at *
    try generalize P.pow u0b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule13_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule13.conditions rule13.body rule13.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule13] at hc'
  simp only [rule13, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule13] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := ((-1) * (env "b"))) (by grind)).const_add
        ((3 * (env "a")))).congr fun v => by
      slope_values [rule13]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule13] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (2 * (env "b"))) (by grind)).const_add
        ((3 * (env "a")))).congr fun v => by
      slope_values [rule13]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule13.heads]) rule13_cut (.inl rfl)
    fun E => rule13_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule13]))

theorem rule19_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule19.conditions rule19.body F'
      [((.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b"))
        (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a"))
        (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d")
        (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul
        (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))),
        (.var "p")), ((.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d")))
        (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))))
        (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule19.conditions F' rule19.result rule19.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule19] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "p" = p at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain ⟨hW, hZ⟩ := hz
  obtain ⟨hE, hT⟩ := hF
  have t0 := L.pow.ne_zero _ _ hT
  have w0 := L.pow.ne_zero _ _ hW
  have z0 := L.pow.ne_zero _ _ hZ
  have k0 : 4 * (c ^ 2 + -1 * 3 * b * d) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 q2)
  obtain ⟨κ, k1⟩ : ∃ κ, 4 * (c ^ 2 + -1 * 3 * b * d) ^ 3 * κ = 1 := ⟨_, mul_inv_cancel₀ k0⟩
  have ev : a + b * x + c * x ^ 2 + d * x ^ 3 = κ *
      (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) *
      (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) ^ 2 := by
    refine mul_left_cancel₀ k0 ?_
    linear_combination (27 * a * d ^ 2 - c ^ 3 - 9 * d * (c ^ 2 - 3 * b * d) * x) * q1 -
      (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) *
        (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) ^ 2 * k1
  refine ⟨⟨⟨hE, hW⟩, hZ⟩, ⟨⟨t0, hT⟩, ⟨w0, hW⟩, z0, hZ⟩, ?_, ?_⟩
  · have s := slope_of_product (u' := b + c * (2 * x ^ 1) + d * (3 * x ^ 2))
      (v' := d * (c ^ 2 + -1 * 3 * b * d))
      (w' := 2 * (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) *
        (2 * (c ^ 2 + -1 * 3 * b * d))) t0 w0 (pow_ne_zero 2 z0) ev (by
        refine mul_left_cancel₀ k0 ?_
        linear_combination (-9 * d * (c ^ 2 - 3 * b * d)) * q1 -
          (d * (c ^ 2 + -1 * 3 * b * d) * (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) *
            x) ^ 2 +
            (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) *
              (2 * (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) *
              (2 * (c ^ 2 + -1 * 3 * b * d)))) * k1)
    have s2 : 2 * (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) *
        (2 * (c ^ 2 + -1 * 3 * b * d)) * ((b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) *
          x) ^ 2)⁻¹ =
        2 * (2 * (c ^ 2 + -1 * 3 * b * d) *
          (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x)⁻¹) := by
      generalize b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x = y at *
      field_simp
    linear_combination p * s + p * s2
  · have n1 := L.pow_ne hW
    have n2 := L.pow_ne hZ
    generalize P.pow (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x)
      p = y1 at *
    generalize P.pow (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) (2 * p) = y2 at *
    field_simp

theorem rule19_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule19.conditions rule19.body rule19.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule19] at hc'
  simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule19] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := ((env "d") * (((env "c")) ^ 2 +
        ((((-1) * 3) * (env "b")) * (env "d"))))) (by grind)).const_add
        (((((env "c")) ^ 3 + (((((-1) * 4) * (env "b")) * (env "c")) * (env "d"))) +
        ((9 * (env "a")) * ((env "d")) ^ 2)))).congr fun v => by
      slope_values [rule19]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule19] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (2 * (((env "c")) ^ 2 +
        ((((-1) * 3) * (env "b")) * (env "d"))))) (by grind)).const_add
        ((((env "b") * (env "c")) + ((((-1) * 9) * (env "a")) * (env "d"))))).congr fun v => by
      slope_values [rule19]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule19.heads]) rule19_cut (.inl rfl)
    fun E => rule19_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule19]))

end OSR.Rubi.S1_3_1
