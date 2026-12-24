module

public import OSR.Rubi.C1.S1_1_1_4.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.1.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule46_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule46.conditions rule46.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))),
        (.app2 .mul (.var "m") (.var "r"))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x"))), (.app2 .mul (.var "n") (.var "r"))),
        ((.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))),
        (.app2 .mul (.var "p") (.var "r"))), ((.app2 .add (.var "g")
        (.app2 .mul (.var "h") (.var "x"))), (.app2 .mul (.var "q") (.var "r")))]) :
    AntiderivRecHoldsF I P "x" rule46.conditions F' rule46.result rule46.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule46] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have d0 : P.powDefined ((a + (b * x))) (m) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerValue.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := m) n0
  have d1 : P.powDefined ((c + (d * x))) (n) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerValue.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := n) n1
  have d2 : P.powDefined ((e + (f * x))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have y2 := (PowerValue.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((g + (h * x))) (q) := by grind
  have n3 := L.pow.ne_zero _ _ d3
  have y3 := (PowerValue.self d3).ne_zero L
  have s3 := L.pow_sub_one (p := q) n3
  have d4 : P.powDefined (((((i * P.pow ((a + (b * x))) (m)) * P.pow ((c + (d * x))) (n)) * P.pow
      ((e + (f * x))) (p)) * P.pow ((g + (h * x))) (q))) (r) := by grind
  have n4 := L.pow.ne_zero _ _ d4
  have k4 : i ≠ 0 := fun h => n4 (by rw [h]; simp)
  have y4 := (PowerValue.self d4).ne_zero L
  have s4 := L.pow_sub_one (p := r) n4
  have d5 : P.powDefined ((a + (b * x))) ((m * r)) := by grind
  have y5 := (PowerValue.self d5).ne_zero L
  have d6 : P.powDefined ((c + (d * x))) ((n * r)) := by grind
  have y6 := (PowerValue.self d6).ne_zero L
  have d7 : P.powDefined ((e + (f * x))) ((p * r)) := by grind
  have y7 := (PowerValue.self d7).ne_zero L
  have d8 : P.powDefined ((g + (h * x))) ((q * r)) := by grind
  have y8 := (PowerValue.self d8).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2, s3, s4]
    try generalize P.pow ((g + (h * x))) ((q * r)) = g8 at *
    try generalize P.pow ((e + (f * x))) ((p * r)) = g7 at *
    try generalize P.pow ((c + (d * x))) ((n * r)) = g6 at *
    try generalize P.pow ((a + (b * x))) ((m * r)) = g5 at *
    try generalize P.pow (((((i * P.pow ((a + (b * x))) (m)) * P.pow ((c + (d * x))) (n)) * P.pow
      ((e + (f * x))) (p)) * P.pow ((g + (h * x))) (q))) (r) = g4 at *
    try generalize P.pow ((g + (h * x))) (q) = g3 at *
    try generalize P.pow ((e + (f * x))) (p) = g2 at *
    try generalize P.pow ((c + (d * x))) (n) = g1 at *
    try generalize P.pow ((a + (b * x))) (m) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((g + (h * x))) ((q * r)) = g8 at *
    try generalize P.pow ((e + (f * x))) ((p * r)) = g7 at *
    try generalize P.pow ((c + (d * x))) ((n * r)) = g6 at *
    try generalize P.pow ((a + (b * x))) ((m * r)) = g5 at *
    try generalize P.pow (((((i * P.pow ((a + (b * x))) (m)) * P.pow ((c + (d * x))) (n)) * P.pow
      ((e + (f * x))) (p)) * P.pow ((g + (h * x))) (q))) (r) = g4 at *
    try generalize P.pow ((g + (h * x))) (q) = g3 at *
    try generalize P.pow ((e + (f * x))) (p) = g2 at *
    try generalize P.pow ((c + (d * x))) (n) = g1 at *
    try generalize P.pow ((a + (b * x))) (m) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule46_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule46.conditions rule46.body rule46.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule46] at hc'
  simp only [rule46, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule46] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v =>
        by
      slope_values [rule46]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule46] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v =>
        by
      slope_values [rule46]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule46] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "f")) (by grind)).const_add ((env "e"))).congr fun v =>
        by
      slope_values [rule46]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule46] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "h")) (by grind)).const_add ((env "g"))).congr fun v =>
        by
      slope_values [rule46]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule46.heads]) rule46_cut (.inl rfl)
    fun E => rule46_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule46]))

end OSR.Rubi.S1_1_1_4
