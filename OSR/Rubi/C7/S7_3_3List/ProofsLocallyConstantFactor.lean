module

public import OSR.Rubi.C7.S7_3_3List.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 7.3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S7_3_3List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule38_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule38.conditions listRule38.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
        (.pow (.var "d") (.int (-1))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule38.conditions F' listRule38.result listRule38.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule38] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have a0 : PowerValue P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + ((c * (x) ^ 2) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + ((c * (x) ^ 2) * (d)⁻¹))) (p)
      (P.pow ((1 + ((c * (x) ^ 2) * (d)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (c + (d * ((x) ^ 2)⁻¹)) = (d) * (x ^ 2)⁻¹ * ((1 + ((c * (x) ^ 2) * (d)⁻¹))) := by
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * ((x) ^ 2)⁻¹))) (p) (P.pow ((c + (d * ((x) ^ 2)⁻¹))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * ((-1) * ((x) ^ 2) ^ (-2 : ℤ) * (2 * x ^ 1 * 1)))) * ((c + (d * ((x) ^ 2)⁻¹)))⁻¹ =
      ((-2)) * x⁻¹ + (((c * (2 * x ^ 1 * 1)) * (d)⁻¹)) * ((1 + ((c * (x) ^ 2) * (d)⁻¹)))⁻¹ :=
      slope_monomial u0n v00n x0 (by
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * ((x) ^ 2)⁻¹)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + ((c * (x) ^ 2) * (d)⁻¹)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule38_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule38.conditions listRule38.body listRule38.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule38] at hc'
  simp only [listRule38, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule38] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule38]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule38] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c") * ((env "d"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [listRule38]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule38_v2fractional_complex : CRule.HoldsFX listRule38.heads listRule38 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule38.heads]) listRule38_cut
      (.inl rfl)
    fun E => listRule38_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule38]))

theorem listRule37_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule37.conditions listRule37.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))), (.var "p")),
        ((.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule37.conditions F' listRule37.result listRule37.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule37] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2⟩ := hc
  have a0 : PowerValue P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + (((-1) * a) * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + (((-1) * a) * x))) (p) (P.pow ((1 + (((-1) * a) * x))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have dv10 : P.powDefined ((1 + (a * x))) (p) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerValue P ((1 + (a * x))) (p) (P.pow ((1 + (a * x))) (p)) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  have d3 := v10.1
  have e0 : (c + (d * ((x) ^ 2)⁻¹)) = (d) * (x ^ 2)⁻¹ * ((1 + (((-1) * a) * x))) * ((1 + (a * x)))
      := by
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * ((x) ^ 2)⁻¹))) (p) (P.pow ((c + (d * ((x) ^ 2)⁻¹))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * ((-1) * ((x) ^ 2) ^ (-2 : ℤ) * (2 * x ^ 1 * 1)))) * ((c + (d * ((x) ^ 2)⁻¹)))⁻¹ =
      ((-2)) * x⁻¹ + ((((-1) * a) * 1)) * ((1 + (((-1) * a) * x)))⁻¹ + ((a * 1)) * ((1 + (a * x)))⁻¹
      := slope_monomial₂ u0n v00n v10n x0 (by
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * ((x) ^ 2)⁻¹)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + (((-1) * a) * x)) = v0b at *
    generalize (1 + (a * x)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v1b (p) = yv1 at *
    try generalize P.pow u0b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule37_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule37.conditions listRule37.body listRule37.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule37] at hc'
  simp only [listRule37, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule37] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule37]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule37] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := ((-1) * (env "a"))) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [listRule37]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule37] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "a")) (by grind)).const_add (1)).congr fun v => by
      slope_values [listRule37]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule37_v2fractional_complex : CRule.HoldsFX listRule37.heads listRule37 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule37.heads]) listRule37_cut
      (.inl rfl)
    fun E => listRule37_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule37]))

theorem listRule54_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule54.conditions listRule54.body F'
      [((.var "x"), (.var "p")), ((.app2 .add (.int 1) (.app2 .mul (.var "c")
        (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule54.conditions F' listRule54.result listRule54.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule54] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have a0 : PowerValue P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + (c * ((d * x))⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + (c * ((d * x))⁻¹))) (p) (P.pow ((1 + (c * ((d * x))⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (c + (d * x)) = (d) * x * ((1 + (c * ((d * x))⁻¹))) := by
    all_goals try generalize P.pow x (p) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * x))) (p) (P.pow ((c + (d * x))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (1) * x⁻¹ + ((c *
      ((-1) * ((d * x)) ^ (-2 : ℤ) * (d * 1)))) * ((1 + (c * ((d * x))⁻¹)))⁻¹ := slope_monomial u0n
      v00n x0 (by
    try generalize P.pow x (p) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + (c * ((d * x))⁻¹)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (p) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule54_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule54.conditions listRule54.body listRule54.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule54] at hc'
  simp only [listRule54, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule54] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule54]
      try ring⟩
  · exact ⟨(hF.and (eventually_ne_nhds t0)).mono fun v hv => by
      obtain ⟨hv, v0⟩ := hv
      slope_values [listRule54] at hv ⊢
      grind,
      (((((Varies.var t).const_mul (c := (env "d")) (by grind)).inv
        ((eventually_ne_nhds t0).mono fun v hv => by
      have v0 : v ≠ 0 := hv
      first
        | exact mul_ne_zero (by grind) v0
        | exact mul_ne_zero (by grind) (pow_ne_zero _ v0)
        | exact pow_ne_zero _ v0
        | exact v0)).const_mul (c := (env "c")) (by grind)).const_add (1)).congr fun v => by
      slope_values [listRule54]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule54_v2fractional_complex : CRule.HoldsFX listRule54.heads listRule54 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule54.heads]) listRule54_cut
      (.inl rfl)
    fun E => listRule54_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule54]))

end OSR.Rubi.S7_3_3List
