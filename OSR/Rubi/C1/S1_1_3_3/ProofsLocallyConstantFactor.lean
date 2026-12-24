module

public import OSR.Rubi.C1.S1_1_3_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule73_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule73.conditions rule73.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.var "q"))])
        :
    AntiderivRecHoldsF I P "x" rule73.conditions F' rule73.result rule73.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule73] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "mn" = mn, env "n" = n, env "p"
      = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d4 := a1.1
  obtain ⟨d5, w5⟩ := ((PowerValue.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((d + (c * P.pow (x) (n)))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((d + (c * P.pow (x) (n)))) (q) (P.pow ((d + (c * P.pow (x) (n)))) (q)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d7, w7⟩ := (v00.add L ((PowerValue.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d8 := v00.1
  have e0 : (c + (d * P.pow (x) (((-1) * n)))) = P.pow x (((-1) * n)) * ((d + (c * P.pow (x) (n))))
      := by
    try simp only [w2, w3, w5, w6]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * q)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((c + (d * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  obtain ⟨d10, w10⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((d * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((c + (d * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ + ((c * (n * P.pow x (n + -1)))) *
      ((d + (c * P.pow (x) (n))))⁻¹ := slope_monomial u0n v00n x0 (by
    try simp only [w2, w3, w5, w6]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w10 ⊢
    generalize (d + (c * P.pow (x) (n))) = v0b at *
    try simp only [w2, w3, w5, w6, w7, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      natPow_zpow, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule73_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule73.conditions rule73.body rule73.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule73] at hc'
  simp only [rule73, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule73] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule73]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule73] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule73] at hv
      grind)).const_mul (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rule73]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule73_v2fractional_complex : CRule.HoldsFX rule73.heads rule73 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule73.heads]) rule73_cut (.inl rfl)
    fun E => rule73_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule73]))

theorem listRule57_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule57.conditions listRule57.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.var "q"))])
        :
    AntiderivRecHoldsF I P "x" listRule57.conditions F' listRule57.result listRule57.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule57] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "mn" = mn, env "n" = n, env "p"
      = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d4 := a1.1
  obtain ⟨d5, w5⟩ := ((PowerValue.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((d + (c * P.pow (x) (n)))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((d + (c * P.pow (x) (n)))) (q) (P.pow ((d + (c * P.pow (x) (n)))) (q)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d7, w7⟩ := (v00.add L ((PowerValue.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d8 := v00.1
  have e0 : (c + (d * P.pow (x) (((-1) * n)))) = P.pow x (((-1) * n)) * ((d + (c * P.pow (x) (n))))
      := by
    try simp only [w2, w3, w5, w6]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * q)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((c + (d * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  obtain ⟨d10, w10⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((d * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((c + (d * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ + ((c * (n * P.pow x (n + -1)))) *
      ((d + (c * P.pow (x) (n))))⁻¹ := slope_monomial u0n v00n x0 (by
    try simp only [w2, w3, w5, w6]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w10 ⊢
    generalize (d + (c * P.pow (x) (n))) = v0b at *
    try simp only [w2, w3, w5, w6, w7, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      natPow_zpow, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule57_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule57.conditions listRule57.body listRule57.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule57] at hc'
  simp only [listRule57, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule57] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule57]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule57] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [listRule57] at hv
      grind)).const_mul (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [listRule57]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule57_v2fractional_complex : CRule.HoldsFX listRule57.heads listRule57 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule57.heads]) listRule57_cut
      (.inl rfl)
    fun E => listRule57_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule57]))

end OSR.Rubi.S1_1_3_3
