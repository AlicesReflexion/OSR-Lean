module

public import OSR.Rubi.C4.S4_1_2_2.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.2.2: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi.S4_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule96_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule96_offCut.conditions rule96_offCut.body F'
      [((.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule96_offCut.conditions F' rule96_offCut.result
      rule96_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule96_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (g * I.fn .sec (e + f * x)) (p) := by assumption
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (g) (2 * ↑j) := by
    have := L.pow.int_defined (g) ((2 * j)) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (g) (2 * ↑j) = (g) ^ j * (g) ^ j := by
    rw [← zpow_add₀ (by assumption), ← two_mul, ← L.pow.pow_int]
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
    generalize P.pow (g * I.fn .sec (e + f * x)) (p) = Y0 at *
    generalize P.pow (a + b * I.sin (e + f * x)) (m) = Y1 at *
    generalize P.pow (c + d * I.sin (e + f * x)) (n) = Y2 at *
    generalize P.pow (g * I.cos (e + f * x)) (p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule96_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule96_offCut.conditions rule96_offCut.body rule96_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule96_offCut] at hc' hF
  simp only [rule96_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule96_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "g")) (by grind)).congr fun v => by
      slope_values [rule96_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule96_offCut_v2fractional_complex : CRule.HoldsFX rule96_offCut.heads rule96_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule96_offCut.heads]) rule96_offCut_cut (.inl rfl)
    fun E => rule96_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule96_offCut]))

theorem rule97_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule97_offCut.conditions rule97_offCut.body F'
      [((.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule97_offCut.conditions F' rule97_offCut.result
      rule97_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule97_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (g * I.fn .csc (e + f * x)) (p) := by assumption
  have h2 : P.powDefined (a + b * I.cos (e + f * x)) (m) := by assumption
  have h3 : P.powDefined (c + d * I.cos (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (g * I.sin (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ h3
  have n4 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ h3
  have u4 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (g) (2 * ↑j) := by
    have := L.pow.int_defined (g) ((2 * j)) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (g) (2 * ↑j) = (g) ^ j * (g) ^ j := by
    rw [← zpow_add₀ (by assumption), ← two_mul, ← L.pow.pow_int]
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
    generalize P.pow (g * I.fn .csc (e + f * x)) (p) = Y0 at *
    generalize P.pow (a + b * I.cos (e + f * x)) (m) = Y1 at *
    generalize P.pow (c + d * I.cos (e + f * x)) (n) = Y2 at *
    generalize P.pow (g * I.sin (e + f * x)) (p) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule97_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule97_offCut.conditions rule97_offCut.body rule97_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule97_offCut] at hc' hF
  simp only [rule97_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule97_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "g")) (by grind)).congr fun v => by
      slope_values [rule97_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule97_offCut_v2fractional_complex : CRule.HoldsFX rule97_offCut.heads rule97_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule97_offCut.heads]) rule97_offCut_cut (.inl rfl)
    fun E => rule97_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule97_offCut]))

end OSR.Rubi.S4_1_2_2
