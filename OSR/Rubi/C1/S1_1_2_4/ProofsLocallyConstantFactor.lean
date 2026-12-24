module

public import OSR.Rubi.C1.S1_1_2_4.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.2.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule10.conditions rule10.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 4)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule10.conditions F' rule10.result rule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule10] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : P.powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : P.powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (p + -1 * K) (u' := (b * (2 * x ^ 1 * 1))) (v' := (d * (2 * x ^ 1 * 1)))
    (z' := ((b * d) * (4 * x ^ 3 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real := by
  refine ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule10] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExt.realWith E).powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : (PowerExt.realWith E).powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule10_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule10] at hc'
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [rule10])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule10.heads]) rule10_cut (.inl rfl)
    fun E => rule10_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule10]))

theorem rule12_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule12.conditions rule12.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule12.conditions F' rule12.result rule12.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule12] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2⟩ := hc
  subst hj1
  have sc0 : (e * x) = e * (x) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right) sc0 (by grind) (by grind)
  rw [sg0]
  have a0 : PowerValue P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (((PowerValue.int L x0 j1).zpow L (-2)).add L a0).congr
      (b := (2 * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (a1.add L a0).congr (b := (m + (2 * p))) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (b * (x) ^ 2) = (b) * x ^ 2 := by
    try simp only [w1, w2]
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((b * (x) ^ 2)) (p) (P.pow ((b * (x) ^ 2)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  obtain ⟨d5, w5⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c51 := L.pow.int_defined (b) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w5 ⊢
    try simp only [w1, w2, w5, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, w2, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, natPow_zpow,
      inv_pow]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (p) = yv0 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rule12_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule12.conditions rule12.body rule12.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule12] at hc'
  simp only [rule12, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule12] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule12]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule12.heads]) rule12_cut (.inl rfl)
    fun E => rule12_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule12]))

end OSR.Rubi.S1_1_2_4
