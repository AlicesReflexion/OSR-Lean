module

public import OSR.Rubi.C1.S1_4_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.4.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule44_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule44.conditions rule44.body F'
      [((.app2 .add (.app2 .mul (.var "a1") (.var "a2"))
        (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule44.conditions F' rule44.result rule44.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule44] at hc hF hz ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "d" = d,
      env "n" = n, env "non2" = non2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = non2 := q1.symm
  have hx : P.powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : P.powDefined (a1 + (b1 * P.pow (x) ((n * (2)⁻¹)))) p := by grind
  have h2 : P.powDefined (a2 + (b2 * P.pow (x) ((n * (2)⁻¹)))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * P.pow (x) (n))) =
      (a1 + (b1 * P.pow (x) ((n * (2)⁻¹)))) * (a2 + (b2 * P.pow (x) ((n * (2)⁻¹)))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (p + -1 * K) (u' := (b1 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
      (v' := (b2 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
    (z' := ((b1 * b2) * (n * P.pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real := by
  refine ⟨by simp [Supported, rule44.heads], fun E _ => rule44_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule44] at hc hx ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "d" = d,
      env "n" = n, env "non2" = non2, env "p" = p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = non2 := q1.symm
  have hx : (PowerExt.realWith E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExt.realWith E).powDefined (a1 + (b1 * (PowerExt.realWith E).pow (x)
      ((n * (2)⁻¹)))) p := by grind
  have h2 : (PowerExt.realWith E).powDefined (a2 + (b2 * (PowerExt.realWith E).pow (x)
      ((n * (2)⁻¹)))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * (PowerExt.realWith E).pow (x) (n))) =
      (a1 + (b1 * (PowerExt.realWith E).pow (x) ((n * (2)⁻¹)))) *
        (a2 + (b2 * (PowerExt.realWith E).pow (x) ((n * (2)⁻¹)))) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule44_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule44.conditions rule44.body rule44.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule44] at hc'
  simp only [rule44, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rule44] at hv ⊢
      have h1 : (PowerExt.complexWith E).powDefined v (env "n" * 2⁻¹) := by grind
      have h2 := (Laws.complexWith E).dom_two_mul h1
      rwa [show 2 * (env "n" * 2⁻¹) = env "n" by ring] at h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule44.heads]) rule44_cut (.inl rfl)
    fun E => rule44_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule44]))

theorem rule45_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule45.conditions rule45.body F'
      [((.app2 .add (.app2 .mul (.var "a1") (.var "a2"))
        (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule45.conditions F' rule45.result rule45.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule45] at hc hF hz ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (n * (2)⁻¹) = non2 := q1.symm
  obtain rfl : (2 * n) = n2 := q2.symm
  have hx : P.powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : P.powDefined (a1 + (b1 * P.pow (x) ((n * (2)⁻¹)))) p := by grind
  have h2 : P.powDefined (a2 + (b2 * P.pow (x) ((n * (2)⁻¹)))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * P.pow (x) (n))) =
      (a1 + (b1 * P.pow (x) ((n * (2)⁻¹)))) * (a2 + (b2 * P.pow (x) ((n * (2)⁻¹)))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (p + -1 * K) (u' := (b1 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
      (v' := (b2 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
    (z' := ((b1 * b2) * (n * P.pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real := by
  refine ⟨by simp [Supported, rule45.heads], fun E _ => rule45_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule45] at hc hx ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (n * (2)⁻¹) = non2 := q1.symm
  obtain rfl : (2 * n) = n2 := q2.symm
  have hx : (PowerExt.realWith E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExt.realWith E).powDefined (a1 + (b1 * (PowerExt.realWith E).pow (x)
      ((n * (2)⁻¹)))) p := by grind
  have h2 : (PowerExt.realWith E).powDefined (a2 + (b2 * (PowerExt.realWith E).pow (x)
      ((n * (2)⁻¹)))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * (PowerExt.realWith E).pow (x) (n))) =
      (a1 + (b1 * (PowerExt.realWith E).pow (x) ((n * (2)⁻¹)))) *
        (a2 + (b2 * (PowerExt.realWith E).pow (x) ((n * (2)⁻¹)))) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule45_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule45.conditions rule45.body rule45.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule45] at hc'
  simp only [rule45, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rule45] at hv ⊢
      have h1 : (PowerExt.complexWith E).powDefined v (env "n" * 2⁻¹) := by grind
      have h2 := (Laws.complexWith E).dom_two_mul h1
      rwa [show 2 * (env "n" * 2⁻¹) = env "n" by ring] at h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule45.heads]) rule45_cut (.inl rfl)
    fun E => rule45_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule45]))

theorem rule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule47.conditions rule47.body F'
      [((.app2 .add (.app2 .mul (.var "e1") (.var "e2"))
        (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n")))),
        (.var "r"))]) :
    AntiderivRecHoldsF I P "x" rule47.conditions F' rule47.result rule47.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule47] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e1" = e1, env "e2" = e2, env
      "f1" = f1, env "f2" = f2, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q, env "r" = r at
      *
  generalize I.ext.fn "k" [r] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = n2 := q1.symm
  have hx : P.powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : P.powDefined (e1 + (f1 * P.pow (x) ((n * (2)⁻¹)))) r := by grind
  have h2 : P.powDefined (e2 + (f2 * P.pow (x) ((n * (2)⁻¹)))) r := by grind
  have e0 : ((e1 * e2) + ((f1 * f2) * P.pow (x) (n))) =
      (e1 + (f1 * P.pow (x) ((n * (2)⁻¹)))) * (e2 + (f2 * P.pow (x) ((n * (2)⁻¹)))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (r + -1 * K) (u' := (f1 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
      (v' := (f2 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
    (z' := ((f1 * f2) * (n * P.pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real := by
  refine ⟨by simp [Supported, rule47.heads], fun E _ => rule47_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule47] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e1" = e1, env "e2" = e2, env
      "f1" = f1, env "f2" = f2, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q, env "r" = r at
      *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = n2 := q1.symm
  have hx : (PowerExt.realWith E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExt.realWith E).powDefined (e1 + (f1 * (PowerExt.realWith E).pow (x)
      ((n * (2)⁻¹)))) r := by grind
  have h2 : (PowerExt.realWith E).powDefined (e2 + (f2 * (PowerExt.realWith E).pow (x)
      ((n * (2)⁻¹)))) r := by grind
  have e0 : ((e1 * e2) + ((f1 * f2) * (PowerExt.realWith E).pow (x) (n))) =
      (e1 + (f1 * (PowerExt.realWith E).pow (x) ((n * (2)⁻¹)))) *
        (e2 + (f2 * (PowerExt.realWith E).pow (x) ((n * (2)⁻¹)))) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule47_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule47.conditions rule47.body rule47.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule47] at hc'
  simp only [rule47, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rule47] at hv ⊢
      have h1 : (PowerExt.complexWith E).powDefined v (env "n" * 2⁻¹) := by grind
      have h2 := (Laws.complexWith E).dom_two_mul h1
      rwa [show 2 * (env "n" * 2⁻¹) = env "n" by ring] at h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule47.heads]) rule47_cut (.inl rfl)
    fun E => rule47_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule47]))

end OSR.Rubi.S1_4_1
