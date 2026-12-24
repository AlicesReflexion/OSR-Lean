module

public import OSR.Rubi.C1.S1_1_1_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.1.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule29_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule29.conditions rule29.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "n") (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule29.conditions F' rule29.result rule29.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule29] at hc hF hz ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := (a0.add L a2).congr (b := (m + (n * p))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (n)) = (a) * P.pow x (n) := by
    try simp only [w4, w5]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * p)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((a * P.pow (x) (n))) (p) (P.pow ((a * P.pow (x) (n))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [w4, w5, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * p)) = y2 at *
    try generalize P.pow u0b (p) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule29_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule29.conditions rule29.body rule29.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule29] at hc'
  simp only [rule29, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule29] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule29]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule29.heads]) rule29_cut (.inl rfl)
    fun E => rule29_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule29]))

theorem rule38_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule38.conditions rule38.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")), ((.var "x"), (.var "k")),
        ((.var "x"), (.app2 .mul (.var "k") (.var "r"))),
        ((.var "x"), (.app2 .mul (.var "m") (.var "p"))),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule38.conditions F' rule38.result rule38.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule38] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "k" = k, env "m" = m, env "n" = n, env "p" =
      p, env "q" = q, env "r" = r, env "u" = u at *
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x (k) (P.pow x (k)) := ⟨by grind, rfl⟩
  have a3 : PowerValue P x ((k * r)) (P.pow x ((k * r))) := ⟨by grind, rfl⟩
  have a4 : PowerValue P x ((m * p)) (P.pow x ((m * p))) := ⟨by grind, rfl⟩
  have a5 : PowerValue P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have na4 := a4.ne_zero L
  have na5 := a5.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := ((a3.add L a4).add L a5).congr (b := (((m * p) + (n * q)) + (k * r)))
      (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (m + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerValue.int L x0 (-1)).add L a2).congr (b := (k + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (m)) = (a) * P.pow x (m) := by
    try simp only [w4, w5, w6, w7]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals try generalize P.pow x ((k * r)) = y3 at *
    all_goals try generalize P.pow x ((m * p)) = y4 at *
    all_goals try generalize P.pow x ((n * q)) = y5 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((a * P.pow (x) (m))) (p) (P.pow ((a * P.pow (x) (m))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d8 := u00.1
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (b * P.pow (x) (n)) = (b) * P.pow x (n) := by
    try simp only [w4, w5, w6, w7]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals try generalize P.pow x ((k * r)) = y3 at *
    all_goals try generalize P.pow x ((m * p)) = y4 at *
    all_goals try generalize P.pow x ((n * q)) = y5 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P ((b * P.pow (x) (n))) (q) (P.pow ((b * P.pow (x) (n))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d9 := u10.1
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have e2 : (c * P.pow (x) (k)) = (c) * P.pow x (k) := by
    try simp only [w4, w5, w6, w7]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals try generalize P.pow x ((k * r)) = y3 at *
    all_goals try generalize P.pow x ((m * p)) = y4 at *
    all_goals try generalize P.pow x ((n * q)) = y5 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u20 : PowerValue P ((c * P.pow (x) (k))) (r) (P.pow ((c * P.pow (x) (k))) (r)) :=
      ⟨by grind, rfl⟩
  have u2n := L.pow.ne_zero _ _ u20.1
  have nu20 := u20.ne_zero L
  have d10 := u20.1
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u2n (by rw [e2]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (m)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (b * P.pow (x) (n)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    obtain ⟨u2b, hu2⟩ : ∃ u, u = (c * P.pow (x) (k)) := ⟨_, rfl⟩
    have f2 := hu2.trans e2
    simp only [← hu2] at nu20 u2n ⊢
    try simp only [w4, w5, w6, w7, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x (k) = y2 at *
    try generalize P.pow x ((k * r)) = y3 at *
    try generalize P.pow x ((m * p)) = y4 at *
    try generalize P.pow x ((n * q)) = y5 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    try generalize P.pow u2b (r) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule38_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule38.conditions rule38.body rule38.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule38] at hc'
  simp only [rule38, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule38] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule38]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule38.heads]) rule38_cut (.inl rfl)
    fun E => rule38_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule38]))

theorem rule39_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule39.conditions rule39.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "m") (.var "p"))),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule39.conditions F' rule39.result rule39.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule39] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  generalize I.ext.fn "k1" [q] = K2 at *
  obtain ⟨⟨_, j1, hj1⟩, ⟨_, j2, hj2⟩⟩ := hc
  subst hj1
  subst hj2
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x ((m * p)) (P.pow x ((m * p))) := ⟨by grind, rfl⟩
  have a3 : PowerValue P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (((a2.add L a3).add L ((a0.zpow L j1).zpow L (-1))).add L
      ((a1.zpow L j2).zpow L (-1))).congr (b := ((m * (p + ((-1) * ((j1 : ℤ) : 𝕜)))) +
      (n * (q + ((-1) * ((j2 : ℤ) : 𝕜)))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a2.add L a3).congr (b := ((m * p) + (n * q))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (m + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (m)) = (a) * P.pow x (m) := by
    try simp only [w3, w4, w5, w6]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((m * p)) = y2 at *
    all_goals try generalize P.pow x ((n * q)) = y3 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((a * P.pow (x) (m))) (p) (P.pow ((a * P.pow (x) (m))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d7 := u00.1
  obtain ⟨d8, w8⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (b * P.pow (x) (n)) = (b) * P.pow x (n) := by
    try simp only [w3, w4, w5, w6]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((m * p)) = y2 at *
    all_goals try generalize P.pow x ((n * q)) = y3 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P ((b * P.pow (x) (n))) (q) (P.pow ((b * P.pow (x) (n))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d9 := u10.1
  obtain ⟨d10, w10⟩ := (u10.add L ((PowerValue.int L u1n j2).zpow L (-1))).congr
      (b := (q + ((-1) * ((j2 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c101 := L.pow.int_defined (a) j1 (by simp_all)
  have c102 := L.pow.int_defined (b) j2 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (m)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w8 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (b * P.pow (x) (n)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z12 := congrArg (· ^ j2) f1
    simp only [mul_zpow] at z12
    simp only [← hu1] at nu10 u1n w10 ⊢
    try simp only [w3, w4, w5, w6, w8, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z12, w3, w4, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      natPow_zpow, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((m * p)) = y2 at *
    try generalize P.pow x ((n * q)) = y3 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule39_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule39.conditions rule39.body rule39.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule39] at hc'
  simp only [rule39, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule39] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule39]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule39.heads]) rule39_cut (.inl rfl)
    fun E => rule39_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule39]))

theorem rule40_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule40.conditions rule40.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "m") (.var "n")))]) :
    AntiderivRecHoldsF I P "x" rule40.conditions F' rule40.result rule40.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule40] at hc hF hz ⊢
  generalize env "a" = a, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x ((m * n)) (P.pow x ((m * n))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (m + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d3 := a1.1
  obtain ⟨d4, w4⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (n)) = (a) * P.pow x (n) := by
    try simp only [w2, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((m * n)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((a * P.pow (x) (n))) (m) (P.pow ((a * P.pow (x) (n))) (m)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c61 := L.pow.int_defined (a) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    try simp only [w2, w4, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w4, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, natPow_zpow,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((m * n)) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule40_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule40.conditions rule40.body rule40.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule40] at hc'
  simp only [rule40, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule40] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule40]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule40.heads]) rule40_cut (.inl rfl)
    fun E => rule40_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule40]))

theorem rule34_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule34.conditions rule34.body F'
      [((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "i") (.var "p"))),
        ((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "j") (.var "q"))),
        ((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "k") (.var "r")))]) :
    AntiderivRecHoldsF I P "x" rule34.conditions F' rule34.result rule34.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule34] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "i" = i, env "j" = j, env "k" =
      k, env "m" = m, env "p" = p, env "q" = q, env "r" = r, env "u" = u at *
  have a0 : PowerValue P x (i) (P.pow x (i)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x (k) (P.pow x (k)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (i + (-1)))
      (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (j + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L a2).congr (b := (k + (-1)))
      (by push_cast; ring)
  have e0 : (b * P.pow (x) (i)) = (b) * P.pow x (i) := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((b * P.pow (x) (i))) (p) (P.pow ((b * P.pow (x) (i))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d7 := u00.1
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (c * P.pow (x) (j)) = (c) * P.pow x (j) := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P ((c * P.pow (x) (j))) (q) (P.pow ((c * P.pow (x) (j))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d8 := u10.1
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have e2 : (d * P.pow (x) (k)) = (d) * P.pow x (k) := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u20 : PowerValue P ((d * P.pow (x) (k))) (r) (P.pow ((d * P.pow (x) (k))) (r)) :=
      ⟨by grind, rfl⟩
  have u2n := L.pow.ne_zero _ _ u20.1
  have nu20 := u20.ne_zero L
  have d9 := u20.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u2n (by rw [e2]; simp)
  have e3 : (a * x) = (a) * x := by
    try simp only [w4, w5, w6]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals try generalize P.pow x (k) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u30 : PowerValue P ((a * x)) (m) (P.pow ((a * x)) (m)) := ⟨by grind, rfl⟩
  have u3n := L.pow.ne_zero _ _ u30.1
  have nu30 := u30.ne_zero L
  have u31 : PowerValue P ((a * x)) ((i * p)) (P.pow ((a * x)) ((i * p))) := ⟨by grind, rfl⟩
  have nu31 := u31.ne_zero L
  have u32 : PowerValue P ((a * x)) ((j * q)) (P.pow ((a * x)) ((j * q))) := ⟨by grind, rfl⟩
  have nu32 := u32.ne_zero L
  have u33 : PowerValue P ((a * x)) ((k * r)) (P.pow ((a * x)) ((k * r))) := ⟨by grind, rfl⟩
  have nu33 := u33.ne_zero L
  have d10 := u30.1
  obtain ⟨d11, w11⟩ := ((u31.add L u32).add L u33).congr (b := (((i * p) + (j * q)) + (k * r)))
      (by push_cast; ring)
  obtain ⟨d12, w12⟩ := (((u30.add L u31).add L u32).add L u33).congr
      (b := (((m + (i * p)) + (j * q)) + (k * r))) (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u3n (by rw [e3]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * P.pow (x) (i)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c * P.pow (x) (j)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    obtain ⟨u2b, hu2⟩ : ∃ u, u = (d * P.pow (x) (k)) := ⟨_, rfl⟩
    have f2 := hu2.trans e2
    simp only [← hu2] at nu20 u2n ⊢
    obtain ⟨u3b, hu3⟩ : ∃ u, u = (a * x) := ⟨_, rfl⟩
    have f3 := hu3.trans e3
    simp only [← hu3] at nu30 nu31 nu32 nu33 u3n w11 w12 ⊢
    try simp only [w4, w5, w6, w11, w12, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (i) = y0 at *
    try generalize P.pow x (j) = y1 at *
    try generalize P.pow x (k) = y2 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    try generalize P.pow u2b (r) = yv2 at *
    try generalize P.pow u3b (m) = yv3 at *
    try generalize P.pow u3b ((i * p)) = yv4 at *
    try generalize P.pow u3b ((j * q)) = yv5 at *
    try generalize P.pow u3b ((k * r)) = yv6 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule34_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule34.conditions rule34.body rule34.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule34] at hc'
  simp only [rule34, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule34] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "a")) (by
      have h := hF.self_of_nhds
      slope_values [rule34] at h
      exact left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _
        (show (PowerExt.complexWith E).powDefined ((env "a") * t) ((env "m")) by grind)))).const_add
          (0)).congr fun v => by
      slope_values [rule34]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule34.heads]) rule34_cut (.inl rfl)
    fun E => rule34_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule34]))

theorem rule35_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule35.conditions rule35.body F'
      [((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "i") (.var "p"))),
        ((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "j") (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule35.conditions F' rule35.result rule35.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule35] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "i" = i, env "j" = j, env "m" = m, env "p" =
      p, env "q" = q, env "u" = u at *
  have a0 : PowerValue P x (i) (P.pow x (i)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (i + (-1)))
      (by push_cast; ring)
  obtain ⟨d4, w4⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (j + (-1)))
      (by push_cast; ring)
  have e0 : (b * P.pow (x) (i)) = (b) * P.pow x (i) := by
    try simp only [w3, w4]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((b * P.pow (x) (i))) (p) (P.pow ((b * P.pow (x) (i))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : (c * P.pow (x) (j)) = (c) * P.pow x (j) := by
    try simp only [w3, w4]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P ((c * P.pow (x) (j))) (q) (P.pow ((c * P.pow (x) (j))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d6 := u10.1
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have e2 : (a * x) = (a) * x := by
    try simp only [w3, w4]
    all_goals try generalize P.pow x (i) = y0 at *
    all_goals try generalize P.pow x (j) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u20 : PowerValue P ((a * x)) (m) (P.pow ((a * x)) (m)) := ⟨by grind, rfl⟩
  have u2n := L.pow.ne_zero _ _ u20.1
  have nu20 := u20.ne_zero L
  have u21 : PowerValue P ((a * x)) ((i * p)) (P.pow ((a * x)) ((i * p))) := ⟨by grind, rfl⟩
  have nu21 := u21.ne_zero L
  have u22 : PowerValue P ((a * x)) ((j * q)) (P.pow ((a * x)) ((j * q))) := ⟨by grind, rfl⟩
  have nu22 := u22.ne_zero L
  have d7 := u20.1
  obtain ⟨d8, w8⟩ := (u21.add L u22).congr (b := ((i * p) + (j * q))) (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((u20.add L u21).add L u22).congr (b := ((m + (i * p)) + (j * q)))
      (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u2n (by rw [e2]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * P.pow (x) (i)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c * P.pow (x) (j)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    obtain ⟨u2b, hu2⟩ : ∃ u, u = (a * x) := ⟨_, rfl⟩
    have f2 := hu2.trans e2
    simp only [← hu2] at nu20 nu21 nu22 u2n w8 w9 ⊢
    try simp only [w3, w4, w8, w9, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (i) = y0 at *
    try generalize P.pow x (j) = y1 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    try generalize P.pow u2b (m) = yv2 at *
    try generalize P.pow u2b ((i * p)) = yv3 at *
    try generalize P.pow u2b ((j * q)) = yv4 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule35_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule35.conditions rule35.body rule35.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule35] at hc'
  simp only [rule35, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule35] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "a")) (by
      have h := hF.self_of_nhds
      slope_values [rule35] at h
      exact left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _
        (show (PowerExt.complexWith E).powDefined ((env "a") * t) ((env "m")) by grind)))).const_add
          (0)).congr fun v => by
      slope_values [rule35]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule35.heads]) rule35_cut (.inl rfl)
    fun E => rule35_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule35]))

theorem rule36_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule36.conditions rule36.body F'
      [((.app2 .mul (.var "a") (.var "x")), (.app2 .mul (.var "i") (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule36.conditions F' rule36.result rule36.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule36] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "i" = i, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q4, q2, q3⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have hm : P.powDefined (a * x) m := by grind
  have hi : P.powDefined x i := by grind
  have hb : P.powDefined (b * P.pow x i) p := by grind
  have ax0 := L.pow.ne_zero _ _ hz
  have x0 := right_ne_zero_of_mul ax0
  obtain ⟨m1, g1⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hb hb (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.mul_int x i j hi
  obtain ⟨l, hl⟩ := q4
  subst hl
  have ei : (l : 𝕜) * (j : 𝕜) = ((l * j : ℤ) : 𝕜) := by push_cast; rfl
  have m3 := L.pow.int_defined a (l * j) q2
  obtain ⟨m4, g4⟩ := L.alg.combo L.pow 1 0 (-(l * j)) (l * (p + -1 * j)) hz hz (by push_cast; ring)
  obtain ⟨m5, g5⟩ := L.alg.add _ _ _ hm hz
  have m6 := L.pow.int_defined b j q3
  refine ⟨by grind, by grind, by ring, ?_⟩
  have n1 := L.pow_ne hz
  have n2 := zpow_ne_zero j q3
  have n3 := zpow_ne_zero (l * j) q2
  have n4 := zpow_ne_zero (l * j) x0
  rw [g1, g4, g5, ei, L.pow.pow_int, L.pow.pow_int]
  simp only [L.pow.pow_int, zpow_neg, zpow_zero, zpow_one, mul_one, mul_zpow, ← zpow_mul]
  generalize P.pow (a * x) (l * p) = y1 at *
  generalize a ^ (l * j) = y2 at *
  generalize x ^ (l * j) = y3 at *
  generalize b ^ j = y4 at *
  field_simp

theorem rule36_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule36.conditions rule36.body rule36.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule36] at hc'
  simp only [rule36, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule36] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "a")) (by grind)).const_add (0)).congr fun v => by
      slope_values [rule36]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule36.heads]) rule36_cut (.inl rfl)
    fun E => rule36_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule36]))

end OSR.Rubi.S1_1_1_1
