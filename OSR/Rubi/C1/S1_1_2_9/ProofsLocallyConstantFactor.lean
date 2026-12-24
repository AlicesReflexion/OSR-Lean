module

public import OSR.Rubi.C1.S1_1_2_9.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.2.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule10.conditions rule10.body F'
      [((.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul
        (.app2 .mul (.var "d") (.var "f")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule10.conditions F' rule10.result rule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule10] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨hm, q, _, ⟨_, j, hj⟩, hc⟩ := hc
  subst hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e0 : c * e + d * f * x ^ 2 = (c + d * x) * (e + f * x) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (m + -1 * K) u0 v0 e0 (show d * f * (2 * x ^ 1) = d * (e + f * x) +
      (c + d * x) * f by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real := by
  refine ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule10] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨hm, q, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, -⟩ := hx
  subst hm
  exact defined_of_eq_product h1 h2 (by linear_combination (-x) * q)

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

theorem rule86_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule86.conditions rule86.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule86.conditions F' rule86.result rule86.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule86] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * (x) ^ 2)) p := by grind
  have e0 : (a + (c * (x) ^ 2)) = (1) * (((d + (e * x))) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))) :=
      by grind
  have h2 : P.powDefined (d + (e * x)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.product_under (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := product_slope_under (u' := (c * (2 * x ^ 1 * 1))) (v' := (e * 1))
      (w' := ((c * 1) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * x))) (m) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, by linear_combination (p + -1 * K) * l, by rw [g0'];
      linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5⟩

theorem rule86_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule86.conditions rule86.body rule86.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule86] at hc'
  simp only [rule86, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule86] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rule86]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule86] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rule86]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule86_v2fractional_complex : CRule.HoldsFX rule86.heads rule86 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule86.heads]) rule86_cut (.inl rfl)
    fun E => rule86_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule86]))

end OSR.Rubi.S1_1_2_9
