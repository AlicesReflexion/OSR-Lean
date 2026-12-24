module

public import OSR.Rubi.C1.S1_2_3_6.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.3.6: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule5.conditions listRule5.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.var "n")))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule5.conditions F' listRule5.result listRule5.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule5] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((4 * c)) * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (x) (n)))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := ((2 * c) * (n * P.pow x (n + -1)))) u0 w0 e0
      (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d * x)) (m)) * (I.ext.fn "Pq" [x]) * h5

theorem listRule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule5.conditions listRule5.body listRule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule5] at hc'
  simp only [listRule5, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule5] at hv ⊢
      grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [listRule5] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [listRule5]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule5.heads]) listRule5_cut (.inl rfl)
    fun E => listRule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule5]))

theorem rule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule6.conditions rule6.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule6.conditions F' rule6.result rule6.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule6] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  have q1 := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have a0 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (d * x) = (d) * x := by
    try simp only [w2]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((d * x)) (m) (P.pow ((d * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [w2, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule6_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule6.conditions rule6.body rule6.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule6] at hc'
  simp only [rule6, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule6] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule6]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule6.heads]) rule6_cut (.inl rfl)
    fun E => rule6_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule6]))

theorem rule21_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule21.conditions rule21.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule21.conditions F' rule21.result rule21.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule21] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  have q1 := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have a0 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (d * x) = (d) * x := by
    try simp only [w2]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((d * x)) (m) (P.pow ((d * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [w2, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule21_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule21.conditions rule21.body rule21.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule21] at hc'
  simp only [rule21, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule21] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule21]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule21.heads]) rule21_cut (.inl rfl)
    fun E => rule21_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule21]))

theorem rule23_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule23.conditions rule23.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule23.conditions F' rule23.result rule23.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule23] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  have q1 := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have a0 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (d * x) = (d) * x := by
    try simp only [w2]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((d * x)) (m) (P.pow ((d * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [w2, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule23_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule23.conditions rule23.body rule23.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule23] at hc'
  simp only [rule23, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule23] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule23]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23.heads]) rule23_cut (.inl rfl)
    fun E => rule23_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule23]))

theorem rule19_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule19.conditions rule19.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule19.conditions F' rule19.result rule19.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule19] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain rfl := q1
  obtain ⟨k, hk⟩ := q2
  have hd : P.powDefined (d * x) m := by grind
  have y0 := L.pow.ne_zero _ _ hd
  have d0 := left_ne_zero_of_mul y0
  have x0 := right_ne_zero_of_mul y0
  have rx := L.root_of_half _ _ 1 hz (by norm_num)
  have ry := L.root_of_half _ _ k hd (by push_cast; linear_combination hk)
  obtain ⟨m1, e1⟩ := L.alg.combo L.pow 1 0 (k + -1) m hz hz (by push_cast; linear_combination hk)
  have hy := L.root_pow _ 2⁻¹ ry y0
  obtain ⟨-, e2⟩ := L.alg.combo L.pow 1 0 (k + -1) m hy hy (by push_cast; linear_combination hk)
  have em : m + -1 * 2⁻¹ = ((k + -1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination hk
  have e3 : P.pow d (m + -1 * 2⁻¹) = d ^ (k + -1) := by
    rw [em, L.pow.pow_int]
  have m3 : P.powDefined d (m + -1 * 2⁻¹) := em ▸ L.pow.int_defined _ _ d0
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  rw [e1, e2, e3]
  simp only [zpow_zero, zpow_one, mul_one, mul_zpow, L.pow_half _ x0, L.pow_half _ y0]
  have r0 := L.root_ne rx x0
  field_simp

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real := by
  refine ⟨by simp [Supported, rule19.heads], fun E _ => rule19_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule19] at hc hx ⊢
  have x0 : 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    have h := positive_of_defined q3
    slope_values [rule19] at h
    exact h
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨k, hk⟩ := q2
  have hd : (PowerExt.realWith E).powDefined (d * x) m := by grind
  have ry := (Laws.realWith E).root_of_half _ _ k hd (by
    push_cast; linear_combination hk)
  have y0 := (Laws.realWith E).pow.ne_zero _ _ hd
  exact defined_of_mul_or ((Laws.realWith E).root_pow _ 2⁻¹ ry y0) (.inr x0) rfl

theorem rule19_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule19.conditions rule19.body rule19.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule19] at hc'
  simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule19] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule19]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule19.heads]) rule19_cut (.inl rfl)
    fun E => rule19_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule19]))

theorem rule20_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule20.conditions rule20.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule20.conditions F' rule20.result rule20.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule20] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain rfl := q1
  obtain ⟨k, hk⟩ := q2
  have hd : P.powDefined (d * x) m := by grind
  have y0 := L.pow.ne_zero _ _ hd
  have d0 := left_ne_zero_of_mul y0
  have x0 := right_ne_zero_of_mul y0
  have rx := L.root_of_half _ _ 1 hz (by norm_num)
  have ry := L.root_of_half _ _ (k + 1) hd (by push_cast; linear_combination hk)
  obtain ⟨m1, e1⟩ := L.alg.combo L.pow 1 0 k m hz hz (by push_cast; linear_combination hk)
  have hy := L.root_pow _ 2⁻¹ ry y0
  obtain ⟨-, e2⟩ := L.alg.combo L.pow 1 0 k m hy hy (by push_cast; linear_combination hk)
  have em : m + 1 * 2⁻¹ = ((k + 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination hk
  have e3 : P.pow d (m + 1 * 2⁻¹) = d ^ (k + 1) := by
    rw [em, L.pow.pow_int]
  have m3 : P.powDefined d (m + 1 * 2⁻¹) := em ▸ L.pow.int_defined _ _ d0
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  rw [e1, e2, e3]
  have r0 := L.root_ne rx x0
  have r1 := L.root_ne ry y0
  have s0 := L.root_sq _ rx
  have s1 := L.root_sq _ ry
  simp only [zpow_zero, zpow_one, mul_one, mul_zpow, L.pow_half _ x0, L.pow_half _ y0,
    zpow_add₀ d0]
  field_simp
  rw [s0, s1]

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real := by
  refine ⟨by simp [Supported, rule20.heads], fun E _ => rule20_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule20] at hc hx ⊢
  have x0 : 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    have h := positive_of_defined q3
    slope_values [rule20] at h
    exact h
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨k, hk⟩ := q2
  have hd : (PowerExt.realWith E).powDefined (d * x) m := by grind
  have ry := (Laws.realWith E).root_of_half _ _ (k + 1) hd (by
    push_cast; linear_combination hk)
  have y0 := (Laws.realWith E).pow.ne_zero _ _ hd
  exact defined_of_mul_or ((Laws.realWith E).root_pow _ 2⁻¹ ry y0) (.inr x0) rfl

theorem rule20_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule20.conditions rule20.body rule20.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule20] at hc'
  simp only [rule20, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule20] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule20]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule20.heads]) rule20_cut (.inl rfl)
    fun E => rule20_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule20]))

end OSR.Rubi.S1_2_3_6
