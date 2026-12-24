module

public import OSR.Rubi.C4.S4_7_3.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.7.3: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi.S4_7_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule1_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule1_offCut.conditions rule1_offCut.body F'
      [((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule1_offCut.conditions F' rule1_offCut.result
      rule1_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule1_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.sin (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .csc (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (a + b * x))
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 (-1) 0 (n + -1 * m) h2 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.sin (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule1_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule1_offCut.conditions rule1_offCut.body rule1_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule1_offCut] at hc' hF
  simp only [rule1_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule1_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rule1_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule1_offCut_v2fractional_complex : CRule.HoldsFX rule1_offCut.heads rule1_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule1_offCut.heads]) rule1_offCut_cut (.inl rfl)
    fun E => rule1_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule1_offCut]))

theorem rule2_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule2_offCut.conditions rule2_offCut.body F'
      [((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule2_offCut.conditions F' rule2_offCut.result
      rule2_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule2_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.cos (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .sec (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (a + b * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 (-1) 0 (n + -1 * m) h2 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.cos (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule2_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule2_offCut.conditions rule2_offCut.body rule2_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule2_offCut] at hc' hF
  simp only [rule2_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule2_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
      slope_values [rule2_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule2_offCut_v2fractional_complex : CRule.HoldsFX rule2_offCut.heads rule2_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule2_offCut.heads]) rule2_offCut_cut (.inl rfl)
    fun E => rule2_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule2_offCut]))

theorem rule3_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule3_offCut.conditions rule3_offCut.body F'
      [((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule3_offCut.conditions F' rule3_offCut.result
      rule3_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule3_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.tan (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .sec (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (a + b * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (a + b * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 1 0 (m + n) h2 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have u4 := L.alg.ne_zero _ _ z2
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.tan (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule3_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule3_offCut.conditions rule3_offCut.body rule3_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule3_offCut] at hc' hF
  simp only [rule3_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule3_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rule3_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule3_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rule3_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule3_offCut_v2fractional_complex : CRule.HoldsFX rule3_offCut.heads rule3_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule3_offCut.heads]) rule3_offCut_cut (.inl rfl)
    fun E => rule3_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule3_offCut]))

theorem rule4_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule4_offCut.conditions rule4_offCut.body F'
      [((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule4_offCut.conditions F' rule4_offCut.result
      rule4_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule4_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.tan (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .csc (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (a + b * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have gtan0 : I.tan (a + b * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 (inv_ne_zero c0)
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow (-1) 1 0 (m + -1 * n) h2 z2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z2
  have u4 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.tan (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule4_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule4_offCut.conditions rule4_offCut.body rule4_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule4_offCut] at hc' hF
  simp only [rule4_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule4_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rule4_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule4_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rule4_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule4_offCut_v2fractional_complex : CRule.HoldsFX rule4_offCut.heads rule4_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule4_offCut.heads]) rule4_offCut_cut (.inl rfl)
    fun E => rule4_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule4_offCut]))

theorem rule5_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule5_offCut.conditions rule5_offCut.body F'
      [((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule5_offCut.conditions F' rule5_offCut.result
      rule5_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule5_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .cot (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .sec (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.cot_ne _ (by assumption : I.fnDefined .cot (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (a + b * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dcot0 := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (a + b * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow (-1) 1 0 (m + -1 * n) h2 z2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z2
  have u4 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.fn .cot (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule5_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule5_offCut.conditions rule5_offCut.body rule5_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule5_offCut] at hc' hF
  simp only [rule5_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule5_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rule5_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule5_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rule5_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule5_offCut_v2fractional_complex : CRule.HoldsFX rule5_offCut.heads rule5_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule5_offCut.heads]) rule5_offCut_cut (.inl rfl)
    fun E => rule5_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule5_offCut]))

theorem rule6_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule6_offCut.conditions rule6_offCut.body F'
      [((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m")), ((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule6_offCut.conditions F' rule6_offCut.result
      rule6_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule6_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.fn .cot (a + b * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.fn .csc (a + b * x)) (n) := by assumption
  have z1 : P.powDefined (d * I.fn .csc (a + b * x)) (m) := by assumption
  have z2 : P.powDefined (d * I.fn .sec (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z2
  have s0 : I.sin (a + b * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (a + b * x))
  have c0 : I.cos (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dcot0 := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
  have gcot0 : I.fn .cot (a + b * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero c0 (inv_ne_zero s0)
  have q0 := L.fn.sq (a + b * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 1 0 (m + n) h2 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have u4 := L.alg.ne_zero _ _ z2
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0]
    generalize P.pow (c * I.fn .cot (a + b * x)) (m) = Y0 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (n) = Y1 at *
    generalize P.pow (d * I.fn .csc (a + b * x)) (m) = Y2 at *
    generalize P.pow (d * I.fn .sec (a + b * x)) (m) = Y3 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule6_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule6_offCut.conditions rule6_offCut.body rule6_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule6_offCut] at hc' hF
  simp only [rule6_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule6_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rule6_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule6_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).congr fun v => by
        slope_values [rule6_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule6_offCut_v2fractional_complex : CRule.HoldsFX rule6_offCut.heads rule6_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule6_offCut.heads]) rule6_offCut_cut (.inl rfl)
    fun E => rule6_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule6_offCut]))

theorem rule7_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule7_offCut.conditions rule7_offCut.body F'
      [((.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule7_offCut.conditions F' rule7_offCut.result
      rule7_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule7_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.sin (a + b * x)) (m) := by assumption
  have z1 : P.powDefined (c * I.fn .csc (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (a + b * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (a + b * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (c * I.sin (a + b * x)) (m) = Y0 at *
    generalize P.pow (c * I.fn .csc (a + b * x)) (m) = Y1 at *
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
    ((varies_cosecant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rule7_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule7_offCut_v2fractional_complex : CRule.HoldsFX rule7_offCut.heads rule7_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule7_offCut.heads]) rule7_offCut_cut (.inl rfl)
    fun E => rule7_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule7_offCut]))

theorem rule8_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule8_offCut.conditions rule8_offCut.body F'
      [((.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule8_offCut.conditions F' rule8_offCut.result
      rule8_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule8_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  casesm* _ ∧ _
  have h1 : P.powDefined (c * I.cos (a + b * x)) (m) := by assumption
  have z1 : P.powDefined (c * I.fn .sec (a + b * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (a + b * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (a + b * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (a + b * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (c * I.cos (a + b * x)) (m) = Y0 at *
    generalize P.pow (c * I.fn .sec (a + b * x)) (m) = Y1 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule8_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule8_offCut.conditions rule8_offCut.body rule8_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule8_offCut] at hc' hF
  simp only [rule8_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule8_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_secant (E := E) (t := t) (a := (env "a")) (b := (env "b")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "c")) (by grind)).congr fun v => by
      slope_values [rule8_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule8_offCut_v2fractional_complex : CRule.HoldsFX rule8_offCut.heads rule8_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule8_offCut.heads]) rule8_offCut_cut (.inl rfl)
    fun E => rule8_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule8_offCut]))

end OSR.Rubi.S4_7_3
