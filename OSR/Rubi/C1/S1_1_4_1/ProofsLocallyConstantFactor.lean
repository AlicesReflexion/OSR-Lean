module

public import OSR.Rubi.C1.S1_1_4_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.4.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule14_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule14.conditions rule14.body F'
      [((.var "x"), (.var "j")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "j") (.var "p"))),
        ((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x")
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule14.conditions F' rule14.result rule14.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule14] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2⟩ := hc
  subst hj1
  have a0 : PowerValue P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x ((j * p)) (P.pow x ((j * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a2.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (j * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.add L (a0.zpow L (-1))).congr (b := (n + ((-1) * j))) (by push_cast; ring)
  have d5 := a2.1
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
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerValue.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : ((a * P.pow (x) (j)) + (b * P.pow (x) (n))) = P.pow x (j) *
      ((a + (b * P.pow (x) ((n + ((-1) * j)))))) := by
    try simp only [w3, w4, w6, w7, w8]
    all_goals try generalize P.pow x (j) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((j * p)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P (((a * P.pow (x) (j)) + (b * P.pow (x) (n)))) (p)
      (P.pow (((a * P.pow (x) (j)) + (b * P.pow (x) (n)))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((a * (j * P.pow x (j + -1))) + (b * (n * P.pow x (n + -1))))) *
      (((a * P.pow (x) (j)) + (b * P.pow (x) (n))))⁻¹ = (j) * x⁻¹ +
      ((b * ((n + ((-1) * j)) * P.pow x ((n + ((-1) * j)) + -1)))) *
      ((a + (b * P.pow (x) ((n + ((-1) * j))))))⁻¹ := slope_monomial u0n v00n x0 (by
    try simp only [w3, w4, w6, w7, w8]
    try generalize P.pow x (j) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((j * p)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a * P.pow (x) (j)) + (b * P.pow (x) (n))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    generalize (a + (b * P.pow (x) ((n + ((-1) * j))))) = v0b at *
    try simp only [w3, w4, w6, w7, w8, w9, w12, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      natPow_zpow, inv_pow]
    try generalize P.pow x (j) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((j * p)) = y2 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule14_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule14.conditions rule14.body rule14.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule14] at hc'
  simp only [rule14, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule14] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule14]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule14] at hv ⊢
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v (((env "n") + ((-1) * (env "j"))))
        :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "j")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (((varies_power (E := E) (n := ((env "n") + ((-1) * (env "j")))) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule14] at hv
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v (((env "n") + ((-1) * (env "j"))))
        :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "j")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule14]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule14.heads]) rule14_cut (.inl rfl)
    fun E => rule14_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule14]))

end OSR.Rubi.S1_1_4_1
