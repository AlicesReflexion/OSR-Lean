module

public import OSR.Rubi.C1.S1_1_1_6.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.1.6: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule2_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule2.conditions rule2.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule2.conditions F' rule2.result rule2.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule2] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  obtain rfl := q3
  have hU : P.powDefined (a + b * x) m := by grind
  have hW : P.powDefined (c + d * x) m := by grind
  have hV : P.powDefined (a * c + b * d * x ^ 2) m := hz
  have ev : a * c + b * d * x ^ 2 = 1 * (a + b * x) * (c + d * x) := by
    linear_combination -x * q2
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.combo L.pow 1 0 (-j) (m + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.combo L.pow 1 0 (-j) (m + -1 * j) hW hW (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.combo L.pow 1 0 (-j) (m + -1 * j) hV hV (by push_cast; ring)
  have ej : (a * c + b * d * x ^ 2) ^ j = (a + b * x) ^ j * (c + d * x) ^ j := by
    rw [ev, one_mul, mul_zpow]
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := slope_of_product (u' := b * d * (2 * x ^ 1)) (v' := b) (w' := d) v0 u0 w0 ev (by
      linear_combination -q2)
    linear_combination -(m + -1 * j) * s
  · rw [g1, g2, g3]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    have n2 := zpow_ne_zero j u0
    have n3 := zpow_ne_zero j w0
    generalize P.pow (a * c + b * d * x ^ 2) m = y1 at *
    generalize (a + b * x) ^ j = y2 at *
    generalize (c + d * x) ^ j = y3 at *
    field_simp

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real := by
  refine ⟨by simp [Supported, rule2.heads], fun E _ => rule2_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule2] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl := q3
  have ev : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * q2
  rw [ev]
  exact defined_mul (E := E) (show (PowerExt.realWith E).powDefined (a + b * x) m by grind)
    (show (PowerExt.realWith E).powDefined (c + d * x) m by grind)

theorem rule2_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule2.conditions rule2.body rule2.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule2] at hc'
  simp only [rule2, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule2] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((env "b") * (env "d"))) (by grind)).const_add
        (((env "a") * (env "c")))).congr fun v => by
      slope_values [rule2]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule2.heads]) rule2_cut (.inl rfl)
    fun E => rule2_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule2]))

end OSR.Rubi.S1_1_1_6
