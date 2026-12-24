module

public import OSR.Rubi.C4.S4_1_0_1.StatedOffCutFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.0.1: a factor taken out of the integral, over ℂ off its branch cuts -/

namespace OSR.Rubi.S4_1_0_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule27_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule27_offCut.conditions rule27_offCut.body F'
      [((.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule27_offCut.conditions F' rule27_offCut.result
      rule27_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule27_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.cos (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (b * I.fn .sec (e + f * x)) (n) = Y1 at *
    generalize P.pow (b * I.cos (e + f * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule27_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule27_offCut.conditions rule27_offCut.body rule27_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule27_offCut] at hc' hF
  simp only [rule27_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule27_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rule27_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule27_offCut_v2fractional_complex : CRule.HoldsFX rule27_offCut.heads rule27_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule27_offCut.heads]) rule27_offCut_cut (.inl rfl)
    fun E => rule27_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule27_offCut]))

theorem rule28_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule28_offCut.conditions rule28_offCut.body F'
      [((.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule28_offCut.conditions F' rule28_offCut.result
      rule28_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule28_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.cos (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 1 (n + 1) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 1 (n + 1) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (b * I.fn .sec (e + f * x)) (n) = Y1 at *
    generalize P.pow (b * I.cos (e + f * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule28_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule28_offCut.conditions rule28_offCut.body rule28_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule28_offCut] at hc' hF
  simp only [rule28_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule28_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rule28_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule28_offCut_v2fractional_complex : CRule.HoldsFX rule28_offCut.heads rule28_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule28_offCut.heads]) rule28_offCut_cut (.inl rfl)
    fun E => rule28_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule28_offCut]))

theorem rule29_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule29_offCut.conditions rule29_offCut.body F'
      [((.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule29_offCut.conditions F' rule29_offCut.result
      rule29_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule29_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.fn .sec (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.cos (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-1) (n + -1) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-1) (n + -1) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (b * I.fn .sec (e + f * x)) (n) = Y1 at *
    generalize P.pow (b * I.cos (e + f * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule29_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule29_offCut.conditions rule29_offCut.body rule29_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule29_offCut] at hc' hF
  simp only [rule29_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule29_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rule29_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule29_offCut_v2fractional_complex : CRule.HoldsFX rule29_offCut.heads rule29_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule29_offCut.heads]) rule29_offCut_cut (.inl rfl)
    fun E => rule29_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule29_offCut]))

theorem rule30_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule30_offCut.conditions rule30_offCut.body F'
      [((.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))))]) :
    AntiderivRecHoldsF I P "x" rule30_offCut.conditions F' rule30_offCut.result
      rule30_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule30_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [n] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (a * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (b * I.fn .csc (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (a * I.sin (e + f * x)) (m + -1 * n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 (-1) (-j) (n + -1 * ↑j) h1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) (n + -1 * ↑j) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ z1
  have u3 := L.alg.ne_zero _ _ h2
  have i0 : P.powDefined (a * b) (↑j) := by
    have := L.pow.int_defined (a * b) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (a * b) (↑j) = (a * b) ^ ((j : ℤ)) := by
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
    generalize P.pow (a * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (a * I.sin (e + f * x)) (m + -1 * n) = Y1 at *
    generalize P.pow (b * I.fn .csc (e + f * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule30_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule30_offCut.conditions rule30_offCut.body rule30_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule30_offCut] at hc' hF
  simp only [rule30_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule30_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "a")) (by grind)).congr fun v => by
      slope_values [rule30_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule30_offCut_v2fractional_complex : CRule.HoldsFX rule30_offCut.heads rule30_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule30_offCut.heads]) rule30_offCut_cut (.inl rfl)
    fun E => rule30_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule30_offCut]))

end OSR.Rubi.S4_1_0_1
