module

public import OSR.Rubi.C1.S1_2_4_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.4.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule3.conditions rule3.body F'
      [((.var "x"), (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))), ((.var "x"), (.var "n")),
        ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2)
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule3.conditions F' rule3.result rule3.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule3] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "q" = q, env "r" = r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerValue P x ((q * (2)⁻¹)) (P.pow x ((q * (2)⁻¹))) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.zpow L (2)).congr (b := q) (by push_cast; ring)
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := ((a0.zpow L (-2)).add L (a1.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d4 := a0.1
  obtain ⟨d5, w5⟩ := (a1.add L (a0.zpow L (-2))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((a0.zpow L (-4)).add L (a1.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerValue.int L x0 (-1)).add L (a0.zpow L (2))).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d9, w9⟩ := (((PowerValue.int L x0 (-1)).add L (a0.zpow L (-2))).add L
      (a1.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d10, w10⟩ := (((PowerValue.int L x0 (-1)).add L a1).add L (a0.zpow L (-2))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerValue.int L x0 (-1)).add L (a0.zpow L (-4))).add L
      (a1.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹)
      (I.root (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) 2) := ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q)))))
      = P.pow x (q) * (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) := by
    simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11]
    all_goals try generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2 := by grind
  have u0n : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) ((2)⁻¹)
      (I.root ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2) := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : ((((a * (q * P.pow x (q + -1))) + (b * (n * P.pow x (n + -1)))) +
      (c * (((2 * n) + ((-1) * q)) * P.pow x (((2 * n) + ((-1) * q)) + -1))))) *
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))⁻¹ =
      (q) * x⁻¹ + (((b * ((n + ((-1) * q)) * P.pow x ((n + ((-1) * q)) + -1))) +
      (c * ((2 * (n + ((-1) * q))) * P.pow x ((2 * (n + ((-1) * q))) + -1))))) *
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q)))))))⁻¹ :=
      slope_monomial u0n v00n x0 (by
    simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11]
    generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    generalize P.pow x (n) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    try simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize I.root v0b 2 = yv0 at *
    generalize I.root u0b 2 = yv1 at *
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
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule3]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule3] at hv ⊢
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExt.complexWith E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (varies_power_trinomial (E := E) (n := ((env "n") + ((-1) * (env "q")))) ((env "a"))
        (b := (env "b")) (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rule3] at hv
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExt.complexWith E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rule3]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule3.heads]) rule3_cut (.inl rfl)
    fun E => rule3_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule3]))

theorem rule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule5.conditions rule5.body F'
      [((.var "x"), (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))), ((.var "x"), (.var "n")),
        ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2)
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule5.conditions F' rule5.result rule5.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule5] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "q" = q, env "r" = r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerValue P x ((q * (2)⁻¹)) (P.pow x ((q * (2)⁻¹))) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.zpow L (2)).congr (b := q) (by push_cast; ring)
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := ((a0.zpow L (-2)).add L (a1.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d4 := a0.1
  obtain ⟨d5, w5⟩ := (a1.add L (a0.zpow L (-2))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((a0.zpow L (-4)).add L (a1.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerValue.int L x0 (-1)).add L (a0.zpow L (2))).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d9, w9⟩ := (((PowerValue.int L x0 (-1)).add L (a0.zpow L (-2))).add L
      (a1.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d10, w10⟩ := (((PowerValue.int L x0 (-1)).add L a1).add L (a0.zpow L (-2))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerValue.int L x0 (-1)).add L (a0.zpow L (-4))).add L
      (a1.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹)
      (I.root (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) 2) := ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q)))))
      = P.pow x (q) * (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) := by
    simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11]
    all_goals try generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2 := by grind
  have u0n : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) ((2)⁻¹)
      (I.root ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2) := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : ((((a * (q * P.pow x (q + -1))) + (b * (n * P.pow x (n + -1)))) +
      (c * (((2 * n) + ((-1) * q)) * P.pow x (((2 * n) + ((-1) * q)) + -1))))) *
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))⁻¹ =
      (q) * x⁻¹ + (((b * ((n + ((-1) * q)) * P.pow x ((n + ((-1) * q)) + -1))) +
      (c * ((2 * (n + ((-1) * q))) * P.pow x ((2 * (n + ((-1) * q))) + -1))))) *
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q)))))))⁻¹ :=
      slope_monomial u0n v00n x0 (by
    simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11]
    generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    generalize P.pow x (n) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    try simp only [w1, w3, w5, w6, w7, w8, w9, w10, w11, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x ((q * (2)⁻¹)) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize I.root v0b 2 = yv0 at *
    generalize I.root u0b 2 = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule5.conditions rule5.body rule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule5] at hc'
  simp only [rule5, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule5] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule5]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule5] at hv ⊢
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExt.complexWith E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (varies_power_trinomial (E := E) (n := ((env "n") + ((-1) * (env "q")))) ((env "a"))
        (b := (env "b")) (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rule5] at hv
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExt.complexWith E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rule5]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule5.heads]) rule5_cut (.inl rfl)
    fun E => rule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule5]))

theorem rule8_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule8.conditions rule8.body F'
      [((.var "x"), (.var "q")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "p") (.var "q"))),
        ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2)
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule8.conditions F' rule8.result rule8.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule8] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "r" =
      r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerValue P x (q) (P.pow x (q)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x ((p * q)) (P.pow x ((p * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := ((a0.zpow L (-1)).add L (a1.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d4 := a2.1
  obtain ⟨d5, w5⟩ := (a1.add L (a0.zpow L (-1))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((a0.zpow L (-2)).add L (a1.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d9, w9⟩ := (((PowerValue.int L x0 (-1)).add L (a0.zpow L (-1))).add L
      (a1.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d10, w10⟩ := (((PowerValue.int L x0 (-1)).add L a1).add L (a0.zpow L (-1))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerValue.int L x0 (-1)).add L (a0.zpow L (-2))).add L
      (a1.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p) (P.pow
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p))
      := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d12 := v00.1
  have e0 : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q)))))
      = P.pow x (q) * (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) := by
    simp only [w3, w5, w6, w7, w8, w9, w10, w11]
    all_goals try generalize P.pow x (q) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((p * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) (p) (P.pow
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))
      (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d13 := u00.1
  have l0 : ((((a * (q * P.pow x (q + -1))) + (b * (n * P.pow x (n + -1)))) +
      (c * (((2 * n) + ((-1) * q)) * P.pow x (((2 * n) + ((-1) * q)) + -1))))) *
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))⁻¹ =
      (q) * x⁻¹ + (((b * ((n + ((-1) * q)) * P.pow x ((n + ((-1) * q)) + -1))) +
      (c * ((2 * (n + ((-1) * q))) * P.pow x ((2 * (n + ((-1) * q))) + -1))))) *
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q)))))))⁻¹ :=
      slope_monomial u0n v00n x0 (by
    simp only [w3, w5, w6, w7, w8, w9, w10, w11]
    generalize P.pow x (q) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((p * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    try simp only [w3, w5, w6, w7, w8, w9, w10, w11, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (q) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((p * q)) = y2 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule8_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule8.conditions rule8.body rule8.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule8] at hc'
  simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule8] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule8]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule8] at hv ⊢
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExt.complexWith E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (varies_power_trinomial (E := E) (n := ((env "n") + ((-1) * (env "q")))) ((env "a"))
        (b := (env "b")) (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rule8] at hv
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  (((env "n") + ((-1) * (env "q")))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals have b1 : (PowerExt.complexWith E).powDefined v
                  ((2 * ((env "n") + ((-1) * (env "q"))))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "q")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v)
          (a := ((2 * (env "n")) + ((-1) * (env "q")))) (by grind))).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rule8]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule8.heads]) rule8_cut (.inl rfl)
    fun E => rule8_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule8]))

end OSR.Rubi.S1_2_4_1
