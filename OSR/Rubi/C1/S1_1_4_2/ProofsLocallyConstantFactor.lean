module

public import OSR.Rubi.C1.S1_1_4_2.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.4.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_4_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule23_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule23.conditions rule23.body F'
      [((.var "x"), (.var "j")), ((.var "x"), (.var "n")), ((.var "x"), (.var "m")),
        ((.var "x"), (.app2 .mul (.var "j") (.var "p"))),
        ((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x")
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule23.conditions F' rule23.result rule23.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule23] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "m" = m, env "n" = n, env "p" =
      p at *
  generalize I.ext.fn "k" [m] = K1 at *
  generalize I.ext.fn "k1" [p] = K2 at *
  obtain ⟨⟨_, j1, hj1⟩, ⟨_, j2, hj2⟩, q1, q2⟩ := hc
  subst hj1
  subst hj2
  have a0 : PowerValue P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a3 : PowerValue P x ((j * p)) (P.pow x ((j * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (((a2.add L ((PowerValue.int L x0 j1).zpow L (-1))).add L a3).add L
      ((a0.zpow L j2).zpow L (-1))).congr (b := ((m + ((-1) * ((j1 : ℤ) : 𝕜))) +
      (j * (p + ((-1) * ((j2 : ℤ) : 𝕜)))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.add L (a0.zpow L (-1))).congr (b := (n + ((-1) * j))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a2.add L a3).congr (b := (m + (j * p))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (j + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := (((PowerValue.int L x0 (-1)).add L a1).add L (a0.zpow L (-1))).congr
      (b := ((n + ((-1) * j)) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((a + (b * P.pow (x) ((n + ((-1) * j)))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((a + (b * P.pow (x) ((n + ((-1) * j)))))) (p)
      (P.pow ((a + (b * P.pow (x) ((n + ((-1) * j)))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerValue.int L v00n j2).zpow L (-1))).congr
      (b := (p + ((-1) * ((j2 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : (c * x) = (c) * x := by
    try simp only [w3, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (j) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (m) = y2 at *
    all_goals try generalize P.pow x ((j * p)) = y3 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c * x)) (m) (P.pow ((c * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((a * P.pow (x) (j)) + (b * P.pow (x) (n))) = P.pow x (j) *
      ((a + (b * P.pow (x) ((n + ((-1) * j)))))) := by
    try simp only [w3, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (j) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x (m) = y2 at *
    all_goals try generalize P.pow x ((j * p)) = y3 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P (((a * P.pow (x) (j)) + (b * P.pow (x) (n)))) (p)
      (P.pow (((a * P.pow (x) (j)) + (b * P.pow (x) (n)))) (p)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d13 := u10.1
  obtain ⟨d14, w14⟩ := (u10.add L ((PowerValue.int L u1n j2).zpow L (-1))).congr
      (b := (p + ((-1) * ((j2 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l1 : (((a * (j * P.pow x (j + -1))) + (b * (n * P.pow x (n + -1))))) *
      (((a * P.pow (x) (j)) + (b * P.pow (x) (n))))⁻¹ = (j) * x⁻¹ +
      ((b * ((n + ((-1) * j)) * P.pow x ((n + ((-1) * j)) + -1)))) *
      ((a + (b * P.pow (x) ((n + ((-1) * j))))))⁻¹ := slope_monomial u1n v00n x0 (by
    try simp only [w3, w4, w5, w6, w7, w8]
    try generalize P.pow x (j) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x (m) = y2 at *
    try generalize P.pow x ((j * p)) = y3 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c141 := L.pow.int_defined (c) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j2 : ℤ) : 𝕜)) + p)) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((a * P.pow (x) (j)) + (b * P.pow (x) (n))) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z12 := congrArg (· ^ j2) f1
    simp only [mul_zpow] at z12
    simp only [← hu1] at nu10 u1n w14 ⊢
    generalize (a + (b * P.pow (x) ((n + ((-1) * j))))) = v0b at *
    try simp only [w3, w4, w5, w6, w7, w8, w9, w12, w14, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z12, w3, w4, w5, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg,
      zpow_ofNat, natPow_zpow, inv_pow]
    try generalize P.pow x (j) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x (m) = y2 at *
    try generalize P.pow x ((j * p)) = y3 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (m) = yv1 at *
    try generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule23_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule23.conditions rule23.body rule23.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule23] at hc'
  simp only [rule23, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule23] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule23]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule23] at hv ⊢
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v (((env "n") + ((-1) * (env "j"))))
        :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "j")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (((varies_power (E := E) (n := ((env "n") + ((-1) * (env "j")))) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule23] at hv
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v (((env "n") + ((-1) * (env "j"))))
        :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "j")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule23]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23.heads]) rule23_cut (.inl rfl)
    fun E => rule23_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule23]))

end OSR.Rubi.S1_1_4_2
