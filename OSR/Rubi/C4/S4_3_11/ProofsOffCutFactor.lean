module

public import OSR.Rubi.C4.S4_3_11.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.3.11: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi.S4_3_11

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule19_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule19_offCut.conditions rule19_offCut.body F'
      [((.var "x"), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule19_offCut.conditions F' rule19_offCut.result
      rule19_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule19_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (e * x) (m) := by assumption
  have h2 : P.powDefined (a + b * I.tan (c + d * P.pow x n)) (p) := by assumption
  have h3 : P.powDefined (x) (n) := by assumption
  have z1 : P.powDefined (x) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have c0 : I.cos (c + d * P.pow x n) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (c + d * P.pow x n))
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have q0 := L.fn.sq (c + d * P.pow x n)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (e) (↑j) := by
    have := L.pow.int_defined (e) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (e) (↑j) = (e) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
    try push_cast
    try rfl
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (e * x) (m) = Y0 at *
    generalize P.pow (a + b * I.tan (c + d * P.pow x n)) (p) = Y1 at *
    generalize P.pow (x) (n) = Y2 at *
    generalize P.pow (x) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule19_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule19_offCut.conditions rule19_offCut.body rule19_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule19_offCut] at hc' hF
  simp only [rule19_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule19_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((Varies.var t)).congr fun v => by
      slope_values [rule19_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule19_offCut_v2fractional_complex : CRule.HoldsFX rule19_offCut.heads rule19_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule19_offCut.heads]) rule19_offCut_cut (.inl rfl)
    fun E => rule19_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule19_offCut]))

theorem rule20_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule20_offCut.conditions rule20_offCut.body F'
      [((.var "x"), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule20_offCut.conditions F' rule20_offCut.result
      rule20_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule20_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (e * x) (m) := by assumption
  have h2 : P.powDefined (a + b * I.fn .cot (c + d * P.pow x n)) (p) := by assumption
  have h3 : P.powDefined (x) (n) := by assumption
  have z1 : P.powDefined (x) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have s0 : I.sin (c + d * P.pow x n) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (c + d * P.pow x n))
  have Dcot0 := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
  have q0 := L.fn.sq (c + d * P.pow x n)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (e) (↑j) := by
    have := L.pow.int_defined (e) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (e) (↑j) = (e) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
    try push_cast
    try rfl
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (e * x) (m) = Y0 at *
    generalize P.pow (a + b * I.fn .cot (c + d * P.pow x n)) (p) = Y1 at *
    generalize P.pow (x) (n) = Y2 at *
    generalize P.pow (x) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule20_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule20_offCut.conditions rule20_offCut.body rule20_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule20_offCut] at hc' hF
  simp only [rule20_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule20_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((Varies.var t)).congr fun v => by
      slope_values [rule20_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule20_offCut_v2fractional_complex : CRule.HoldsFX rule20_offCut.heads rule20_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule20_offCut.heads]) rule20_offCut_cut (.inl rfl)
    fun E => rule20_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule20_offCut]))

end OSR.Rubi.S4_3_11
