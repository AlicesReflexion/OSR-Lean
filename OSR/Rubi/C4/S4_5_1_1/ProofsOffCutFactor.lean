module

public import OSR.Rubi.C4.S4_5_1_1.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.1.1: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi.S4_5_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule7_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule7_offCut.conditions rule7_offCut.body F'
      [((.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "b") (.int (-1)))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule7_offCut.conditions F' rule7_offCut.result
      rule7_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule7_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (b * I.fn .csc (c + d * x)) (n) := by assumption
  have z1 : P.powDefined (I.sin (c + d * x) * b⁻¹) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (c + d * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (c + d * x))
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (c + d * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-1) (n + -1) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-1) (n + -1) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    generalize P.pow (b * I.fn .csc (c + d * x)) (n) = Y0 at *
    generalize P.pow (I.sin (c + d * x) * b⁻¹) (n) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule7_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule7_offCut.conditions rule7_offCut.body rule7_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule7_offCut] at hc' hF
  simp only [rule7_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule7_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_sine (E := E) (t := t) (a := (env "c")) (b := (env "d")) (by simp_all)).const_mul (c := (env "b")⁻¹) (by grind)).congr fun v => by
      slope_values [rule7_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule7_offCut_v2fractional_complex : CRule.HoldsFX rule7_offCut.heads rule7_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule7_offCut.heads]) rule7_offCut_cut (.inl rfl)
    fun E => rule7_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule7_offCut]))

end OSR.Rubi.S4_5_1_1
