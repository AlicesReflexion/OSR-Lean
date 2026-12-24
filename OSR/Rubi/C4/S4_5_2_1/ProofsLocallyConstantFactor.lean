module

public import OSR.Rubi.C4.S4_5_2_1.Stated
public import OSR.Rubi.C4.S4_5_2_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.5.2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_5_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule3] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m at *
  obtain ⟨q1, q2, ⟨j, hj⟩, hc⟩ := hc
  obtain ⟨⟨d1, h1⟩, d2, h2⟩ := hF
  have s := L.fn.sq (e + f * x)
  have n0 := L.fn.csc_ne _ d1
  have e1 := L.fn.csc_eq (e + f * x)
  have e2 := L.fn.cot_eq (e + f * x)
  have h3 : (a + b * I.fn .csc (e + f * x)) * (c + d * I.fn .csc (e + f * x)) =
      -1 * a * c * I.fn .cot (e + f * x) ^ 2 := by grind
  obtain ⟨u0, v0, w0, r1, r2, h4, h5, h6⟩ := L.conjugate_half hj h1 h2 (by grind) h3
  have d3 := L.fn.cot_of _ n0
  have d4 := FnDeriv.csc L.fn d1 rfl
  have d5 := FnDeriv.cot L.fn d3 rfl
  have l := conjugate_slope (s' := -(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f)
    (w' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) (b := b) (d := d) u0 v0 w0 h3 (by
      have q3 : b * d = -1 * a * c :=
        mul_left_cancel₀ (show a ≠ 0 by grind) (by linear_combination b * q1 + c * q2)
      have q4 : I.fn .cot (e + f * x) ^ 2 = I.fn .csc (e + f * x) ^ 2 - 1 := by
        rw [e1, e2]; field_simp; linear_combination s
      linear_combination (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f) * q1 -
        2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * q3 -
        2 * a * c * I.fn .cot (e + f * x) * f * q4)
  clear s n0 e1 e2 h3 q1 q2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rule3_holdsF (Laws.real)

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rule3_holdsF (Laws.complex)

theorem rule41_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule41.conditions rule41.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m")),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule41.conditions F' rule41.result rule41.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule41] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩, q1, q2, q3⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨⟨d1, h1⟩, d2, h2⟩ := hF
  have s0 := L.fn.csc_ne _ d1
  have b0 := L.pow.ne_zero _ _ z1
  have d0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h1
  have c0 := L.pow.ne_zero _ _ h2
  have D := FnDeriv.csc L.fn d1 rfl
  have eb : b + a * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (a + b * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have ed : d + c * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (c + d * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have l1 := product_slope (2⁻¹ : 𝕜) s0 a0 eb
    (u' := (I.cos (e + f * x)) * f) (v' := b * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := a * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  have l2 := product_slope (2⁻¹ : 𝕜) s0 c0 ed
    (u' := (I.cos (e + f * x)) * f) (v' := d * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := c * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  have hH : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
  have ha : ∀ {u : 𝕜}, P.powDefined u m → I.rootDefined u 2 ∧ I.root u 2 ≠ 0 ∧
      P.pow u m = I.root u 2 * u ^ (j - 1) := fun {u} h => by
    have u0 := L.pow.ne_zero _ _ h
    have r := L.root_of_half _ _ j h (by linear_combination hj)
    refine ⟨r, L.root_ne r u0, ?_⟩
    rw [L.pow.pow_eq (p := 2⁻¹) (j - 1) u0 (by push_cast; linear_combination hj - hH),
      L.pow_half _ u0]
  have hb : ∀ {u : 𝕜}, P.powDefined u n → I.rootDefined u 2 ∧ I.root u 2 ≠ 0 ∧
      I.root u 2 * P.pow u n = u ^ k := fun {u} h => by
    have u0 := L.pow.ne_zero _ _ h
    have r := L.root_of_half _ _ k h (by linear_combination hk)
    refine ⟨r, L.root_ne r u0, ?_⟩
    rw [L.pow.pow_eq (p := 2⁻¹) (k - 1) u0 (by push_cast; linear_combination hk - hH),
      L.pow_half _ u0, ← mul_assoc, ← pow_two, L.root_sq _ r, ← zpow_one_add₀ u0]
    congr 1
    ring
  obtain ⟨r1, w1, e1⟩ := ha z1
  obtain ⟨r2, w2, e2⟩ := hb z2
  obtain ⟨r3, w3, e3⟩ := ha h1
  obtain ⟨r4, w4, e4⟩ := hb h2
  have hs : m + n = ((j - 1 + k : ℤ) : 𝕜) := by
    push_cast
    linear_combination hj + hk - hH
  have g := L.pow.int_defined _ (j - 1 + k) s0
  rw [← hs] at g
  have g0 := L.alg.ne_zero _ _ g
  have e5 : P.pow (I.sin (e + f * x)) (m + n) = (I.sin (e + f * x)) ^ (j - 1) * (I.sin (e + f * x))
      ^ k := by
    rw [hs, L.pow.pow_int, zpow_add₀ s0]
  have s1 := zpow_ne_zero (j - 1) s0
  have s2 := zpow_ne_zero k s0
  refine ⟨by grind, by grind, by linear_combination l1 - l2, ?_⟩
  rw [e5, e1, e3]
  have e6 : (b + a * (I.sin (e + f * x))) ^ (j - 1) = (I.sin (e + f * x)) ^ (j - 1) *
      (a + b * (I.fn .csc (e + f * x))) ^ (j - 1) := by
    rw [eb, mul_zpow]
  have e7 : (d + c * (I.sin (e + f * x))) ^ k = (I.sin (e + f * x)) ^ k *
      (c + d * (I.fn .csc (e + f * x))) ^ k := by rw [ed, mul_zpow]
  rw [e6]
  field_simp
  first
    | linear_combination (a + b * (I.fn .csc (e + f * x))) ^ (j - 1) * (e2 + e7) -
        (I.sin (e + f * x)) ^ k * (a + b * (I.fn .csc (e + f * x))) ^ (j - 1) * e4
    | grind

theorem rule41_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule41.conditions rule41.body rule41.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule41] at hc'
  simp only [rule41, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule41] at hv ⊢
      try grind,
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "a")) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule41]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule41] at hv ⊢
      try grind,
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rule41]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule41.heads]) rule41_cut (.inl rfl)
    fun E => rule41_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule41]))

theorem rule42_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule42.conditions rule42.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m")),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule42.conditions F' rule42.result rule42.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule42] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨q0, q1, q2, q3⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨⟨d1, h1⟩, d2, h2⟩ := hF
  have s0 := L.fn.csc_ne _ d1
  have b0 := L.pow.ne_zero _ _ z1
  have d0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h1
  have c0 := L.pow.ne_zero _ _ h2
  have D := FnDeriv.csc L.fn d1 rfl
  have eb : b + a * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (a + b * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have ed : d + c * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (c + d * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have l1 := product_slope m s0 a0 eb
    (u' := (I.cos (e + f * x)) * f) (v' := b * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := a * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  have l2 := product_slope n s0 c0 ed
    (u' := (I.cos (e + f * x)) * f) (v' := d * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := c * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  have g : P.powDefined (I.sin (e + f * x)) (m + n) := by
    have := L.pow.int_defined _ 0 s0
    rwa [Int.cast_zero, ← q0] at this
  have g0 := L.alg.ne_zero _ _ g
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  refine ⟨by grind, by grind, by linear_combination l1 + l2, ?_⟩
  field_simp

theorem rule42_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule42.conditions rule42.body rule42.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule42] at hc'
  simp only [rule42, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule42] at hv ⊢
      try grind,
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "a")) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule42]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule42] at hv ⊢
      try grind,
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rule42]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule42.heads]) rule42_cut (.inl rfl)
    fun E => rule42_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule42]))

end OSR.Rubi.S4_5_2_1
