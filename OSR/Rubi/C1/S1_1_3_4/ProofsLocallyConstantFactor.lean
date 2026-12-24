module

public import OSR.Rubi.C1.S1_1_3_4.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.3.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule80_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule80.conditions rule80.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.var "q"))])
        :
    AntiderivRecHoldsF I P "x" rule80.conditions F' rule80.result rule80.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule80] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "mn" = mn, env "n"
      = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a1.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a2.add L ((a1.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a0.add L (a2.zpow L (-1))).congr (b := (m + (((-1) * n) * q)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((d + (c * P.pow (x) (n)))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((d + (c * P.pow (x) (n)))) (q) (P.pow ((d + (c * P.pow (x) (n)))) (q)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d8, w8⟩ := (v00.add L ((PowerValue.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d9 := v00.1
  have e0 : (c + (d * P.pow (x) (((-1) * n)))) = P.pow x (((-1) * n)) * ((d + (c * P.pow (x) (n))))
      := by
    try simp only [w3, w4, w5, w6, w7]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((c + (d * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d10 := u00.1
  obtain ⟨d11, w11⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((d * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((c + (d * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ + ((c * (n * P.pow x (n + -1)))) *
      ((d + (c * P.pow (x) (n))))⁻¹ := slope_monomial u0n v00n x0 (by
    try simp only [w3, w4, w5, w6, w7]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w11 ⊢
    generalize (d + (c * P.pow (x) (n))) = v0b at *
    try simp only [w3, w4, w5, w6, w7, w8, w11, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w5, w6, w7, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      natPow_zpow, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule80_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule80.conditions rule80.body rule80.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule80] at hc'
  simp only [rule80, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule80] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule80]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule80] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule80] at hv
      grind)).const_mul (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rule80]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule80_v2fractional_complex : CRule.HoldsFX rule80.heads rule80 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule80.heads]) rule80_cut (.inl rfl)
    fun E => rule80_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule80]))

theorem listRule70_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule70.conditions listRule70.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.var "q"))])
        :
    AntiderivRecHoldsF I P "x" listRule70.conditions F' listRule70.result listRule70.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule70] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "mn" = mn, env "n"
      = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a1.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a2.add L ((a1.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a0.add L (a2.zpow L (-1))).congr (b := (m + (((-1) * n) * q)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((d + (c * P.pow (x) (n)))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((d + (c * P.pow (x) (n)))) (q) (P.pow ((d + (c * P.pow (x) (n)))) (q)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d8, w8⟩ := (v00.add L ((PowerValue.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d9 := v00.1
  have e0 : (c + (d * P.pow (x) (((-1) * n)))) = P.pow x (((-1) * n)) * ((d + (c * P.pow (x) (n))))
      := by
    try simp only [w3, w4, w5, w6, w7]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((c + (d * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d10 := u00.1
  obtain ⟨d11, w11⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((d * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((c + (d * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ + ((c * (n * P.pow x (n + -1)))) *
      ((d + (c * P.pow (x) (n))))⁻¹ := slope_monomial u0n v00n x0 (by
    try simp only [w3, w4, w5, w6, w7]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w11 ⊢
    generalize (d + (c * P.pow (x) (n))) = v0b at *
    try simp only [w3, w4, w5, w6, w7, w8, w11, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w5, w6, w7, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      natPow_zpow, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule70_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule70.conditions listRule70.body listRule70.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule70] at hc'
  simp only [listRule70, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule70] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule70]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule70] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [listRule70] at hv
      grind)).const_mul (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [listRule70]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule70_v2fractional_complex : CRule.HoldsFX listRule70.heads listRule70 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule70.heads]) listRule70_cut
      (.inl rfl)
    fun E => listRule70_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule70]))

end OSR.Rubi.S1_1_3_4
