module

public import OSR.Rubi.C1.S1_4_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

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

/-- A power of a constant sum over the power of a proportional one: every power of `c + d v` has a
value where the one with the exponent `n` has it. -/
theorem rule14_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : PolyLaws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨-, hn⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow_of_nonint _ _ m hn h2
  have p1 := L.alg.add (c + d * v) m n h3 h2
  have h4 := L.pow_ne h3
  refine ⟨p1.1, ⟨h1, h3, h4⟩, ?_⟩
  rw [p1.2]
  generalize P.pow (a + b * v) m = X
  generalize P.pow (c + d * v) m = Y at *
  generalize P.pow (c + d * v) n = Z
  field_simp

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_linear PolyLaws.real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_linear PolyLaws.complex

theorem rule67_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule67.conditions rule67.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))),
        (.app2 .mul (.var "p") (.var "q"))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))), (.app2 .mul (.var "p") (.var "r")))])
        :
    AntiderivRecHoldsF I P "x" rule67.conditions F' rule67.result rule67.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule67] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" =
      p, env "q" = q, env "r" = r, env "u" = u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have d0 : P.powDefined (x) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerValue.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((a + (b * P.pow (x) (n)))) (q) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerValue.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := q) n1
  have d2 : P.powDefined ((c + (d * P.pow (x) (n)))) (r) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have y2 := (PowerValue.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := r) n2
  have d3 : P.powDefined (((e * P.pow ((a + (b * P.pow (x) (n)))) (q)) * P.pow
      ((c + (d * P.pow (x) (n)))) (r))) (p) := by grind
  have n3 := L.pow.ne_zero _ _ d3
  have k3 : e ≠ 0 := fun h => n3 (by rw [h]; simp)
  have y3 := (PowerValue.self d3).ne_zero L
  have s3 := L.pow_sub_one (p := p) n3
  have d4 : P.powDefined ((a + (b * P.pow (x) (n)))) ((p * q)) := by grind
  have y4 := (PowerValue.self d4).ne_zero L
  have d5 : P.powDefined ((c + (d * P.pow (x) (n)))) ((p * r)) := by grind
  have y5 := (PowerValue.self d5).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2, s3]
    try generalize P.pow ((c + (d * P.pow (x) (n)))) ((p * r)) = g5 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * q)) = g4 at *
    try generalize P.pow (((e * P.pow ((a + (b * P.pow (x) (n)))) (q)) * P.pow
      ((c + (d * P.pow (x) (n)))) (r))) (p) = g3 at *
    try generalize P.pow ((c + (d * P.pow (x) (n)))) (r) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((c + (d * P.pow (x) (n)))) ((p * r)) = g5 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * q)) = g4 at *
    try generalize P.pow (((e * P.pow ((a + (b * P.pow (x) (n)))) (q)) * P.pow
      ((c + (d * P.pow (x) (n)))) (r))) (p) = g3 at *
    try generalize P.pow ((c + (d * P.pow (x) (n)))) (r) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule67_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule67.conditions rule67.body rule67.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule67] at hc'
  simp only [rule67, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule67] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule67] at hv
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule67]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule67] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule67] at hv
      grind)).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rule67]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule67.heads]) rule67_cut (.inl rfl)
    fun E => rule67_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule67]))

theorem rule77_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule77.conditions rule77.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))),
        (.app2 .mul (.var "p") (.var "r"))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))), (.app2 .mul (.var "q") (.var "s")))])
        :
    AntiderivRecHoldsF I P "x" rule77.conditions F' rule77.result rule77.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule77] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" =
      n, env "p" = p, env "q" = q, env "r" = r, env "s" = s, env "u" = u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have d0 : P.powDefined (x) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerValue.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((a + (b * P.pow (x) (n)))) (r) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerValue.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := r) n1
  have d2 : P.powDefined ((e * P.pow ((a + (b * P.pow (x) (n)))) (r))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have k2 : e ≠ 0 := fun h => n2 (by rw [h]; simp)
  have y2 := (PowerValue.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((c + (d * P.pow (x) (n)))) (s) := by grind
  have n3 := L.pow.ne_zero _ _ d3
  have y3 := (PowerValue.self d3).ne_zero L
  have s3 := L.pow_sub_one (p := s) n3
  have d4 : P.powDefined ((f * P.pow ((c + (d * P.pow (x) (n)))) (s))) (q) := by grind
  have n4 := L.pow.ne_zero _ _ d4
  have k4 : f ≠ 0 := fun h => n4 (by rw [h]; simp)
  have y4 := (PowerValue.self d4).ne_zero L
  have s4 := L.pow_sub_one (p := q) n4
  have d5 : P.powDefined ((a + (b * P.pow (x) (n)))) ((p * r)) := by grind
  have y5 := (PowerValue.self d5).ne_zero L
  have d6 : P.powDefined ((c + (d * P.pow (x) (n)))) ((q * s)) := by grind
  have y6 := (PowerValue.self d6).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2, s3, s4]
    try generalize P.pow ((c + (d * P.pow (x) (n)))) ((q * s)) = g6 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * r)) = g5 at *
    try generalize P.pow ((f * P.pow ((c + (d * P.pow (x) (n)))) (s))) (q) = g4 at *
    try generalize P.pow ((c + (d * P.pow (x) (n)))) (s) = g3 at *
    try generalize P.pow ((e * P.pow ((a + (b * P.pow (x) (n)))) (r))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (r) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((c + (d * P.pow (x) (n)))) ((q * s)) = g6 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * r)) = g5 at *
    try generalize P.pow ((f * P.pow ((c + (d * P.pow (x) (n)))) (s))) (q) = g4 at *
    try generalize P.pow ((c + (d * P.pow (x) (n)))) (s) = g3 at *
    try generalize P.pow ((e * P.pow ((a + (b * P.pow (x) (n)))) (r))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (r) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule77_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule77.conditions rule77.body rule77.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule77] at hc'
  simp only [rule77, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule77] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule77] at hv
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule77]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule77] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule77] at hv
      grind)).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rule77]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule77_v2fractional_complex : CRule.HoldsFX rule77.heads rule77 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule77.heads]) rule77_cut (.inl rfl)
    fun E => rule77_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule77]))

theorem rule48_normalized_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule48_normalized.conditions rule48_normalized.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))),
        (.app2 .mul (.var "p") (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule48_normalized.conditions F' rule48_normalized.result
      rule48_normalized.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule48_normalized] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q, env "u" =
      u at *
  have q1 := hc
  have d0 : P.powDefined ((d * (a + (b * x)))) (q) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have k0 : d ≠ 0 := fun h => n0 (by rw [h]; simp)
  have y0 := (PowerValue.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := q) n0
  have d1 : P.powDefined ((c * P.pow ((d * (a + (b * x)))) (q))) (p) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have k1 : c ≠ 0 := fun h => n1 (by rw [h]; simp)
  have y1 := (PowerValue.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := p) n1
  have d2 : P.powDefined ((a + (b * x))) ((p * q)) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have y2 := (PowerValue.self d2).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1]
    try generalize P.pow ((a + (b * x))) ((p * q)) = g2 at *
    try generalize P.pow ((c * P.pow ((d * (a + (b * x)))) (q))) (p) = g1 at *
    try generalize P.pow ((d * (a + (b * x)))) (q) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((a + (b * x))) ((p * q)) = g2 at *
    try generalize P.pow ((c * P.pow ((d * (a + (b * x)))) (q))) (p) = g1 at *
    try generalize P.pow ((d * (a + (b * x)))) (q) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule48_normalized_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule48_normalized.conditions rule48_normalized.body rule48_normalized.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule48_normalized] at hc'
  simp only [rule48_normalized, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule48_normalized] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v =>
        by
      slope_values [rule48_normalized]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule48_normalized_v2fractional_complex : CRule.HoldsFX rule48_normalized.heads
    rule48_normalized .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule48_normalized.heads])
      rule48_normalized_cut (.inl rfl)
    fun E => rule48_normalized_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule48_normalized]))

theorem rule49_normalized_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule49_normalized.conditions rule49_normalized.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))),
        (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule49_normalized.conditions F' rule49_normalized.result
      rule49_normalized.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule49_normalized] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q, env "u" = u at *
  have q1 := hc
  have d0 : P.powDefined ((a + (b * x))) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerValue.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((d * P.pow ((a + (b * x))) (n))) (q) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have k1 : d ≠ 0 := fun h => n1 (by rw [h]; simp)
  have y1 := (PowerValue.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := q) n1
  have d2 : P.powDefined ((c * P.pow ((d * P.pow ((a + (b * x))) (n))) (q))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have k2 : c ≠ 0 := fun h => n2 (by rw [h]; simp)
  have y2 := (PowerValue.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((a + (b * x))) (((n * p) * q)) := by grind
  have y3 := (PowerValue.self d3).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2]
    try generalize P.pow ((a + (b * x))) (((n * p) * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((d * P.pow ((a + (b * x))) (n))) (q))) (p) = g2 at *
    try generalize P.pow ((d * P.pow ((a + (b * x))) (n))) (q) = g1 at *
    try generalize P.pow ((a + (b * x))) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((a + (b * x))) (((n * p) * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((d * P.pow ((a + (b * x))) (n))) (q))) (p) = g2 at *
    try generalize P.pow ((d * P.pow ((a + (b * x))) (n))) (q) = g1 at *
    try generalize P.pow ((a + (b * x))) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule49_normalized_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule49_normalized.conditions rule49_normalized.body rule49_normalized.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule49_normalized] at hc'
  simp only [rule49_normalized, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule49_normalized] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v =>
        by
      slope_values [rule49_normalized]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule49_normalized_v2fractional_complex : CRule.HoldsFX rule49_normalized.heads
    rule49_normalized .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule49_normalized.heads])
      rule49_normalized_cut (.inl rfl)
    fun E => rule49_normalized_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule49_normalized]))

theorem rule50_normalized_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule50_normalized.conditions rule50_normalized.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))),
        (.app2 .mul (.var "p") (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule50_normalized.conditions F' rule50_normalized.result
      rule50_normalized.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule50_normalized] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "u" =
      u at *
  obtain ⟨q1, q2⟩ := hc
  have d0 : P.powDefined (x) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerValue.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((a + (b * P.pow (x) (n)))) (q) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerValue.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := q) n1
  have d2 : P.powDefined ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have k2 : c ≠ 0 := fun h => n2 (by rw [h]; simp)
  have y2 := (PowerValue.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((a + (b * P.pow (x) (n)))) ((p * q)) := by grind
  have y3 := (PowerValue.self d3).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2]
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule50_normalized_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule50_normalized.conditions rule50_normalized.body rule50_normalized.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule50_normalized] at hc'
  simp only [rule50_normalized, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule50_normalized] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule50_normalized] at hv
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule50_normalized]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule50_normalized_v2fractional_complex : CRule.HoldsFX rule50_normalized.heads
    rule50_normalized .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule50_normalized.heads])
      rule50_normalized_cut (.inl rfl)
    fun E => rule50_normalized_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule50_normalized]))

theorem rule51_normalized_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule51_normalized.conditions rule51_normalized.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.var "p") (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule51_normalized.conditions F' rule51_normalized.result
      rule51_normalized.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule51_normalized] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "u" =
      u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have d0 : P.powDefined (x) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerValue.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((a + (b * P.pow (x) (n)))) (q) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerValue.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := q) n1
  have d2 : P.powDefined ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have k2 : c ≠ 0 := fun h => n2 (by rw [h]; simp)
  have y2 := (PowerValue.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((1 + ((b * P.pow (x) (n)) * (a)⁻¹))) ((p * q)) := by grind
  have n3 := L.pow.ne_zero _ _ d3
  have y3 := (PowerValue.self d3).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2]
    try generalize P.pow ((1 + ((b * P.pow (x) (n)) * (a)⁻¹))) ((p * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((1 + ((b * P.pow (x) (n)) * (a)⁻¹))) ((p * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule51_normalized_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule51_normalized.conditions rule51_normalized.body rule51_normalized.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule51_normalized] at hc'
  simp only [rule51_normalized, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule51_normalized] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule51_normalized] at hv
      grind)).const_mul (c := (env "b") * ((env "a"))⁻¹) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rule51_normalized]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule51_normalized_v2fractional_complex : CRule.HoldsFX rule51_normalized.heads
    rule51_normalized .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule51_normalized.heads])
      rule51_normalized_cut (.inl rfl)
    fun E => rule51_normalized_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule51_normalized]))

theorem rule18_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule18.conditions rule18.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule18.conditions F' rule18.result rule18.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule18] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "j" = j, env "m" = m, env "n" =
      n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  obtain rfl := q1
  obtain ⟨hD, hx, hQ⟩ := hF
  obtain ⟨dx, hD⟩ := hD
  obtain rfl : p = -m := by linear_combination q2
  obtain ⟨c0, k0⟩ := q6
  have hX := (L.alg.mul_int x n 2 dx).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hX
  have sc : c + d * P.pow x (2 * n) =
      (-1 * b ^ 2 * d⁻¹)⁻¹ * ((a + b * P.pow x n) * (a + -1 * b * P.pow x n)) := by
    rw [hX]
    field_simp
    first
      | linear_combination q3
      | linear_combination -q3
  have hk : (∃ j : ℤ, m = j) ∨ I.lt 0 (-1 * b ^ 2 * d⁻¹) := q5.imp id And.right
  have hK : P.powDefined (-1 * b ^ 2 * d⁻¹) m := by
    rcases hk with ⟨j, rfl⟩ | h
    · exact L.pow.int_defined _ j k0
    · exact J.pos _ _ h
  have hD2 := L.dom_neg hD
  obtain ⟨-, sg⟩ := L.take_conjugates J (z := b * P.pow x n)
    (q4.imp (fun ⟨j, hj⟩ => ⟨-j, by rw [hj]; push_cast; rfl⟩) id) rfl (by ring) (by
      rcases hk with ⟨j, hj⟩ | h
      · exact .inl ⟨-j, by rw [hj]; push_cast; rfl⟩
      · exact .inr (J.pos_inv _ h)) sc hQ hD2 hz
  try rw [show (-1 : 𝕜) * m = -m by ring]
  refine ⟨⟨dx, hz⟩, by grind, ?_⟩
  rw [sg, (J.inv _ _ hK).2, L.pow_neg hD]
  have n1 := L.pow_ne hD
  field_simp

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real := by
  refine ⟨by simp [Supported, rule18.heads], fun E _ => rule18_holdsF (Laws.realWith E)
      (PowerIdentities.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule18] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "j" = j, env "m" = m, env "n" =
      n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q3, q2, q4, q5, q6, q7, q8⟩ := hc
  obtain rfl := q1
  obtain ⟨⟨dx, hD⟩, -, hQ⟩ := hx
  obtain rfl : p = -m := by linear_combination q3
  obtain ⟨c0, k0⟩ := q6
  have hX := ((Laws.realWith E).alg.mul_int x n 2 dx).2
  rw [show n * ((2 : ℤ) : ℝ) = 2 * n by push_cast; ring] at hX
  have sc : (-1 * b ^ 2 * d⁻¹) * (c + d * (PowerExt.realWith E).pow x (2 * n)) =
      (a + b * (PowerExt.realWith E).pow x n) * (a + -1 * b * (PowerExt.realWith E).pow x n) := by
    rw [hX]
    field_simp
    first
      | linear_combination q2
      | linear_combination -q2
  have hz : ∀ j : ℤ, m = j → (PowerExt.realWith E).powDefined
      (a + -1 * b * (PowerExt.realWith E).pow x n) (-m) := fun j hj =>
    .inr ⟨right_ne_zero_of_mul (sc ▸ mul_ne_zero k0 ((Laws.realWith E).pow.ne_zero _ _ hQ)), -j, by
      rw [hj]; push_cast; rfl⟩
  rcases hD with h1 | ⟨-, j, hj⟩
  · rcases hQ with h2 | ⟨-, j, hj⟩
    · rcases q5 with ⟨j, hj⟩ | h3
      · exact hz j hj
      · have h4 := mul_pos (show 0 < -1 * b ^ 2 * d⁻¹ from h3.2) h2
        rw [sc] at h4
        exact .inl ((mul_pos_iff_of_pos_left h1).1 h4)
    · exact hz (-j) (by push_cast; linear_combination -hj)
  · exact hz j hj

theorem rule18_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule18.conditions rule18.body rule18.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule18] at hc'
  simp only [rule18, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule18] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule18] at hv
      grind)).const_mul (c := ((-1) * (env "b"))) (by grind)).const_add ((env "a"))).congr fun v =>
        by
      slope_values [rule18]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule18.heads]) rule18_cut (.inl rfl)
    fun E => rule18_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule18]))

end OSR.Rubi.S1_4_1
