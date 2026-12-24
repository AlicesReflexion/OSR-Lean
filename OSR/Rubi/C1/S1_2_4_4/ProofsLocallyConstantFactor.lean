module

public import OSR.Rubi.C1.S1_2_4_4.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.4.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_4_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule17_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule17.conditions rule17.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "k")), ((.var "x"), (.var "j")),
        ((.var "x"), (.app2 .mul (.var "j") (.var "p"))),
        ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.pow (.var "x") (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j"))))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2)
        (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j"))))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule17.conditions F' rule17.result rule17.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule17] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "k" =
      k, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain rfl : (k + ((-1) * j)) = q := q1.symm
  obtain rfl : ((2 * k) + ((-1) * j)) = n := q2.symm
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (k) (P.pow x (k)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a3 : PowerValue P x ((j * p)) (P.pow x ((j * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L (a2.zpow L (-1))).congr (b := (k + ((-1) * j))) (by push_cast; ring)
  have d3 := a2.1
  have d4 := a1.1
  obtain ⟨d5, w5⟩ := ((a2.zpow L (-1)).add L (a1.zpow L (2))).congr (b := ((2 * k) + ((-1) * j)))
      (by push_cast; ring)
  have d6 := a3.1
  obtain ⟨d7, w7⟩ := ((a2.zpow L (-2)).add L (a1.zpow L (2))).congr (b := (2 * (k + ((-1) * j))))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := (a0.add L a3).congr (b := (m + (j * p))) (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((PowerValue.int L x0 (-1)).add L a2).congr (b := (j + (-1)))
      (by push_cast; ring)
  obtain ⟨d10, w10⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (k + (-1)))
      (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerValue.int L x0 (-1)).add L (a2.zpow L (-1))).add L
      (a1.zpow L (2))).congr (b := (((2 * k) + ((-1) * j)) + (-1))) (by push_cast; ring)
  obtain ⟨d12, w12⟩ := (((PowerValue.int L x0 (-1)).add L a1).add L (a2.zpow L (-1))).congr
      (b := ((k + ((-1) * j)) + (-1))) (by push_cast; ring)
  obtain ⟨d13, w13⟩ := (((PowerValue.int L x0 (-1)).add L (a2.zpow L (-2))).add L
      (a1.zpow L (2))).congr (b := ((2 * (k + ((-1) * j))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((k + ((-1) * j))))) +
      (c * P.pow (x) ((2 * (k + ((-1) * j))))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P (((a + (b * P.pow (x) ((k + ((-1) * j))))) +
      (c * P.pow (x) ((2 * (k + ((-1) * j))))))) (p) (P.pow
      (((a + (b * P.pow (x) ((k + ((-1) * j))))) + (c * P.pow (x) ((2 * (k + ((-1) * j))))))) (p))
      := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d14 := v00.1
  have e0 : (((a * P.pow (x) (j)) + (b * P.pow (x) (k))) + (c * P.pow (x) (((2 * k) + ((-1) * j)))))
      = P.pow x (j) * (((a + (b * P.pow (x) ((k + ((-1) * j))))) +
      (c * P.pow (x) ((2 * (k + ((-1) * j))))))) := by
    simp only [w2, w5, w7, w8, w9, w10, w11, w12, w13]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (k) = y1 at *
    all_goals try generalize P.pow x (j) = y2 at *
    all_goals try generalize P.pow x ((j * p)) = y3 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((((a * P.pow (x) (j)) + (b * P.pow (x) (k))) +
      (c * P.pow (x) (((2 * k) + ((-1) * j)))))) (p) (P.pow
      ((((a * P.pow (x) (j)) + (b * P.pow (x) (k))) + (c * P.pow (x) (((2 * k) + ((-1) * j))))))
      (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d15 := u00.1
  have l0 : ((((a * (j * P.pow x (j + -1))) + (b * (k * P.pow x (k + -1)))) +
      (c * (((2 * k) + ((-1) * j)) * P.pow x (((2 * k) + ((-1) * j)) + -1))))) *
      ((((a * P.pow (x) (j)) + (b * P.pow (x) (k))) + (c * P.pow (x) (((2 * k) + ((-1) * j))))))⁻¹ =
      (j) * x⁻¹ + (((b * ((k + ((-1) * j)) * P.pow x ((k + ((-1) * j)) + -1))) +
      (c * ((2 * (k + ((-1) * j))) * P.pow x ((2 * (k + ((-1) * j))) + -1))))) *
      (((a + (b * P.pow (x) ((k + ((-1) * j))))) + (c * P.pow (x) ((2 * (k + ((-1) * j)))))))⁻¹ :=
      slope_monomial u0n v00n x0 (by
    simp only [w2, w5, w7, w8, w9, w10, w11, w12, w13]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (k) = y1 at *
    generalize P.pow x (j) = y2 at *
    generalize P.pow x ((j * p)) = y3 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (j)) + (b * P.pow (x) (k))) +
      (c * P.pow (x) (((2 * k) + ((-1) * j))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((k + ((-1) * j))))) + (c * P.pow (x) ((2 * (k + ((-1) * j))))))
      = v0b at *
    simp only [w2, w5, w7, w8, w9, w10, w11, w12, w13, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (k) = y1 at *
    generalize P.pow x (j) = y2 at *
    generalize P.pow x ((j * p)) = y3 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule17_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule17.conditions rule17.body rule17.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule17] at hc'
  simp only [rule17, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule17] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule17]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule17] at hv ⊢
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  ((2 * ((env "k") + ((-1) * (env "j"))))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "j")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v)
          (a := ((2 * (env "k")) + ((-1) * (env "j")))) (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (varies_power_trinomial (E := E) (n := ((env "k") + ((-1) * (env "j")))) ((env "a"))
        (b := (env "b")) (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rule17] at hv
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  ((2 * ((env "k") + ((-1) * (env "j"))))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "j")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v)
          (a := ((2 * (env "k")) + ((-1) * (env "j")))) (by grind))).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rule17]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule17.heads]) rule17_cut (.inl rfl)
    fun E => rule17_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule17]))

end OSR.Rubi.S1_2_4_4
