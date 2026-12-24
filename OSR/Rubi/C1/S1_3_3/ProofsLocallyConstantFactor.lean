module

public import OSR.Rubi.C1.S1_3_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule21_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule21.conditions rule21.body F'
      [((.var "x"), (.var "r")), ((.var "x"), (.var "s")),
        ((.var "x"), (.app2 .mul (.var "p") (.var "r"))),
        ((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x")
        (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule21.conditions F' rule21.result rule21.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule21] at hc hF hz ⊢
  generalize env "Fx" = Fx, env "a" = a, env "b" = b, env "p" = p, env "r" = r, env "s" = s at *
  obtain ⟨q1, q2⟩ := hc
  have a0 : PowerValue P x (r) (P.pow x (r)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (s) (P.pow x (s)) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x ((p * r)) (P.pow x ((p * r))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := (a1.add L (a0.zpow L (-1))).congr (b := (s + ((-1) * r))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (r + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L a1).congr (b := (s + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := (((PowerValue.int L x0 (-1)).add L a1).add L (a0.zpow L (-1))).congr
      (b := ((s + ((-1) * r)) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((a + (b * P.pow (x) ((s + ((-1) * r)))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((a + (b * P.pow (x) ((s + ((-1) * r)))))) (p)
      (P.pow ((a + (b * P.pow (x) ((s + ((-1) * r)))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d8 := v00.1
  have e0 : ((a * P.pow (x) (r)) + (b * P.pow (x) (s))) = P.pow x (r) *
      ((a + (b * P.pow (x) ((s + ((-1) * r)))))) := by
    try simp only [w4, w5, w6, w7]
    all_goals try generalize P.pow x (r) = y0 at *
    all_goals try generalize P.pow x (s) = y1 at *
    all_goals try generalize P.pow x ((p * r)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P (((a * P.pow (x) (r)) + (b * P.pow (x) (s)))) (p)
      (P.pow (((a * P.pow (x) (r)) + (b * P.pow (x) (s)))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  have l0 : (((a * (r * P.pow x (r + -1))) + (b * (s * P.pow x (s + -1))))) *
      (((a * P.pow (x) (r)) + (b * P.pow (x) (s))))⁻¹ = (r) * x⁻¹ +
      ((b * ((s + ((-1) * r)) * P.pow x ((s + ((-1) * r)) + -1)))) *
      ((a + (b * P.pow (x) ((s + ((-1) * r))))))⁻¹ := slope_monomial u0n v00n x0 (by
    try simp only [w4, w5, w6, w7]
    try generalize P.pow x (r) = y0 at *
    try generalize P.pow x (s) = y1 at *
    try generalize P.pow x ((p * r)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a * P.pow (x) (r)) + (b * P.pow (x) (s))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (a + (b * P.pow (x) ((s + ((-1) * r))))) = v0b at *
    try simp only [w4, w5, w6, w7, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (r) = y0 at *
    try generalize P.pow x (s) = y1 at *
    try generalize P.pow x ((p * r)) = y2 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule21_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule21.conditions rule21.body rule21.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule21] at hc'
  simp only [rule21, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule21] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule21]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule21] at hv ⊢
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  (((env "s") + ((-1) * (env "r")))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "r")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "s"))
          (by grind))).congr (by push_cast; ring)).1
      all_goals try grind,
      (((varies_power (E := E) (n := ((env "s") + ((-1) * (env "r")))) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule21] at hv
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v
                  (((env "s") + ((-1) * (env "r")))) :=
        ((((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "r")) (by grind)).zpow
          L (-1)).add L (PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "s"))
          (by grind))).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule21]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule21.heads]) rule21_cut (.inl rfl)
    fun E => rule21_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule21]))

end OSR.Rubi.S1_3_3
