module

public import OSR.Rubi.C1.S1_2_4_2.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.4.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_4_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule20_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule20.conditions rule20.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "q")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "p") (.var "q"))),
        ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2)
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule20.conditions F' rule20.result rule20.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule20] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p, env "q" =
      q, env "r" = r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (q) (P.pow x (q)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a3 : PowerValue P x ((p * q)) (P.pow x ((p * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := ((a1.zpow L (-1)).add L (a2.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d5 := a3.1
  obtain ⟨d6, w6⟩ := (a2.add L (a1.zpow L (-1))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((a1.zpow L (-2)).add L (a2.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := (a0.add L a3).congr (b := (m + (p * q))) (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d10, w10⟩ := ((PowerValue.int L x0 (-1)).add L a2).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerValue.int L x0 (-1)).add L (a1.zpow L (-1))).add L
      (a2.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d12, w12⟩ := (((PowerValue.int L x0 (-1)).add L a2).add L (a1.zpow L (-1))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d13, w13⟩ := (((PowerValue.int L x0 (-1)).add L (a1.zpow L (-2))).add L
      (a2.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p) (P.pow
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p))
      := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d14 := v00.1
  have e0 : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q)))))
      = P.pow x (q) * (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) := by
    simp only [w4, w6, w7, w8, w9, w10, w11, w12, w13]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (q) = y1 at *
    all_goals try generalize P.pow x (n) = y2 at *
    all_goals try generalize P.pow x ((p * q)) = y3 at *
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
  have d15 := u00.1
  have l0 : ((((a * (q * P.pow x (q + -1))) + (b * (n * P.pow x (n + -1)))) +
      (c * (((2 * n) + ((-1) * q)) * P.pow x (((2 * n) + ((-1) * q)) + -1))))) *
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))⁻¹ =
      (q) * x⁻¹ + (((b * ((n + ((-1) * q)) * P.pow x ((n + ((-1) * q)) + -1))) +
      (c * ((2 * (n + ((-1) * q))) * P.pow x ((2 * (n + ((-1) * q))) + -1))))) *
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q)))))))⁻¹ :=
      slope_monomial u0n v00n x0 (by
    simp only [w4, w6, w7, w8, w9, w10, w11, w12, w13]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (q) = y1 at *
    generalize P.pow x (n) = y2 at *
    generalize P.pow x ((p * q)) = y3 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    simp only [w4, w6, w7, w8, w9, w10, w11, w12, w13, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (q) = y1 at *
    generalize P.pow x (n) = y2 at *
    generalize P.pow x ((p * q)) = y3 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule20_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule20.conditions rule20.body rule20.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule20] at hc'
  simp only [rule20, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule20] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule20]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule20] at hv ⊢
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
      slope_values [rule20] at hv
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
      slope_values [rule20]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule20.heads]) rule20_cut (.inl rfl)
    fun E => rule20_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule20]))

theorem listRule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule4.conditions listRule4.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))),
        ((.var "x"), (.var "n")), ((.app2 .add (.app2 .add (.var "a")
        (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n")
        (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c")
        (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n")
        (.app2 .mul (.int (-1)) (.var "q"))))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule4.conditions F' listRule4.result listRule4.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule4] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "q" = q, env "r" =
      r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x ((q * (2)⁻¹)) (P.pow x ((q * (2)⁻¹))) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.zpow L (2)).congr (b := q) (by push_cast; ring)
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := ((a1.zpow L (-2)).add L (a2.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d5 := a1.1
  obtain ⟨d6, w6⟩ := (a2.add L (a1.zpow L (-2))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((a1.zpow L (-4)).add L (a2.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := (a0.add L (a1.zpow L (-1))).congr (b := (m + (((-1) * q) * (2)⁻¹)))
      (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((PowerValue.int L x0 (-1)).add L (a1.zpow L (2))).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d10, w10⟩ := ((PowerValue.int L x0 (-1)).add L a2).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerValue.int L x0 (-1)).add L (a1.zpow L (-2))).add L
      (a2.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d12, w12⟩ := (((PowerValue.int L x0 (-1)).add L a2).add L (a1.zpow L (-2))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d13, w13⟩ := (((PowerValue.int L x0 (-1)).add L (a1.zpow L (-4))).add L
      (a2.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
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
    simp only [w2, w4, w6, w7, w8, w9, w10, w11, w12, w13]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x ((q * (2)⁻¹)) = y1 at *
    all_goals try generalize P.pow x (n) = y2 at *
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
    simp only [w2, w4, w6, w7, w8, w9, w10, w11, w12, w13]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x ((q * (2)⁻¹)) = y1 at *
    generalize P.pow x (n) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    simp only [w2, w4, w6, w7, w8, w9, w10, w11, w12, w13, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x ((q * (2)⁻¹)) = y1 at *
    generalize P.pow x (n) = y2 at *
    generalize I.root v0b 2 = yv0 at *
    generalize I.root u0b 2 = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule4_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule4.conditions listRule4.body listRule4.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule4] at hc'
  simp only [listRule4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule4] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule4]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule4] at hv ⊢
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
      slope_values [listRule4] at hv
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
      slope_values [listRule4]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule4_v2fractional_complex : CRule.HoldsFX listRule4.heads listRule4 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule4.heads]) listRule4_cut (.inl rfl)
    fun E => listRule4_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule4]))

end OSR.Rubi.S1_2_4_2
