module

public import OSR.Rubi.C1.S1_1_2_7.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.NoCommonDomain
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.2.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule51_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule51.conditions rule51.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))),
        (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule51.conditions F' rule51.result rule51.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule51] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = ((-1)) * ((((-1) * a) + (((-1) * b) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * (x) ^ 2)) (1 * (4)⁻¹) := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind |
      (have nq := not_integer (x := ((1 * (4)⁻¹) : 𝕜)) 1 4 (by decide) (by norm_num); have pd :=
        @Laws.defined_of_or 𝕜 _ I P; grind)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2))) ((1 * (4)⁻¹)) *
      (P.pow ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹)))⁻¹ * (P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2)))
      ((1 * (4)⁻¹)))⁻¹ = (P.pow ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := ratio_slope (u' := (b * (2 * x ^ 1 * 1))) (v' := (((-1) * b) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-(1 * (4)⁻¹)) * l
  · first
      | linear_combination (1) * ((c + (d * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((c + (d * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((c + (d * x)))⁻¹ * h5)

theorem rule51_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule51.conditions rule51.body rule51.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule51] at hc'
  simp only [rule51, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule51] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((-1) * (env "b"))) (by
      slope_values [rule51] at hc
      grind)).const_add (((-1) * (env "a")))).congr fun v => by
      slope_values [rule51] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule51.heads]) rule51_cut (.inl rfl)
    fun E => rule51_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule51]))

theorem rule54_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule54.conditions rule54.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule54.conditions F' rule54.result rule54.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule54] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 2)) = (a) * ((1 + ((c * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (c * (x) ^ 2)) (1 * (3)⁻¹) := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind |
      (have nq := not_integer (x := ((1 * (3)⁻¹) : 𝕜)) 1 3 (by decide) (by norm_num); have pd :=
        @Laws.defined_of_or 𝕜 _ I P; grind)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((1 + ((c * (x) ^ 2) * (a)⁻¹))) ((1 * (3)⁻¹)) *
      (P.pow ((a + (c * (x) ^ 2))) ((1 * (3)⁻¹)))⁻¹ * (P.pow ((1 + ((c * (x) ^ 2) * (a)⁻¹)))
      ((1 * (3)⁻¹)))⁻¹ = (P.pow ((a + (c * (x) ^ 2))) ((1 * (3)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := ratio_slope (u' := (c * (2 * x ^ 1 * 1))) (v' := ((c * (2 * x ^ 1 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-(1 * (3)⁻¹)) * l
  · first
      | linear_combination (1) * ((d + (e * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((d + (e * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((d + (e * x)))⁻¹ * h5)

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real := by
  refine ⟨by simp [Supported, rule54.heads], fun E _ => rule54_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule54] at hc hx ⊢
  have hk : (∃ j : ℤ, ((1 * (3)⁻¹) : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q2
      slope_values [rule54] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (c * (x) ^ 2)) = (a) * ((1 + ((c * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have nq := not_integer (x := ((1 * (3)⁻¹) : ℝ)) 1 3 (by decide) (by norm_num)
  exact defined_of_mul_or (by grind) hk e0

theorem rule54_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule54.conditions rule54.body rule54.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule54] at hc'
  simp only [rule54, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule54] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rule54] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule54] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule54.heads]) rule54_cut (.inl rfl)
    fun E => rule54_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule54]))

theorem rule22_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule22.conditions rule22.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.var "n")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.var "p")),
        ((.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d"))
        (.var "x"))) (.pow (.var "c") (.int (-1)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1))))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule22.conditions F' rule22.result rule22.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule22] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (c + (d * x)) = c * ((1 + ((d * x) * (c)⁻¹))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := n) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc0 (by grind) (by grind)
  have sc1 : (a + (b * (x) ^ 2)) = a * (((1 + ((d * x) * (c)⁻¹))) *
      (((c + (((-1) * d) * x)) * (c)⁻¹))) := by
    field_simp
    first
      | ring1
      | linear_combination (1) * q1
      | linear_combination (-1) * q1
      | linear_combination (1) * q2
      | linear_combination (-1) * q2
      | linear_combination (1) * q3
      | linear_combination (-1) * q3
      | linear_combination (1) * q4
      | linear_combination (-1) * q4
      | linear_combination (1) * q5
      | linear_combination (-1) * q5
      | linear_combination (1) * q6
      | linear_combination (-1) * q6
      | linear_combination (1) * q7
      | linear_combination (-1) * q7
      | linear_combination (1) * q8
      | linear_combination (-1) * q8
      | grind
  obtain ⟨sk1, sg1⟩ := L.take_conjugates J (a := 1) (z := ((d * x) * (c)⁻¹)) (p := p) (.inr J.one)
      (by ring1) (by
      first | ring1 | (field_simp; done) | (field_simp; ring1) | grind) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc1 (by grind) (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.combo L.pow (u := c) (p := n) (q := n) 1 0 (-1) ((n + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sd1, se1⟩ := L.alg.combo L.pow (u := a) (p := p) (q := p) 1 0 (1) ((p + 1))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sp0, se_0⟩ := L.alg.add ((1 + ((d * x) * (c)⁻¹))) (n) (p) (by grind) (by grind)
  rw [sg0, sg1]
  simp only [se0, se1, se_0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (c)⁻¹) + ((b * (d)⁻¹) * x)) = ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have dv00 : P.powDefined (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)
      (P.pow (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerValue.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  have d2 := v00.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_c : c ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_d : d ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((c + (((-1) * d) * x)) * (c)⁻¹) = (c * (a)⁻¹) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) :=
      by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((a * c * d))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P (((c + (((-1) * d) * x)) * (c)⁻¹)) (p)
      (P.pow (((c + (((-1) * d) * x)) * (c)⁻¹)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  obtain ⟨d4, w4⟩ := ((PowerValue.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : (((((-1) * d) * 1) * (c)⁻¹)) * (((c + (((-1) * d) * x)) * (c)⁻¹))⁻¹ =
      (((b * 1) * (d)⁻¹)) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹)))⁻¹ := slope_ratio u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have pb0 : (c + (((-1) * d) * x)) ≠ 0 := fun h => (L.pow.ne_zero _ (p) (by grind) :
      ((c + (((-1) * d) * x)) * (c)⁻¹) ≠ 0) (by rw [h, zero_mul])
  have t0 : ((((-1) * d) * 1)) * ((c + (((-1) * d) * x)))⁻¹ = (((((-1) * d) * 1) * (c)⁻¹)) *
      (((c + (((-1) * d) * x)) * (c)⁻¹))⁻¹ := by
    first | (field_simp; done) | (field_simp; ring1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((p + 1)) * l0 + ((p + 1)) * t0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((c + (((-1) * d) * x)) * (c)⁻¹) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w4 ⊢
    generalize ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) = v0b at *
    try simp only [w1, w4, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real := by
  refine ⟨by simp [Supported, rule22.heads], fun E _ => rule22_holdsF (Laws.realWith E)
      (PowerIdentities.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule22] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [rule22] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have ha : (∃ j : ℤ, p = j) ∨ 0 < a := q3
  have k1 : a + b * x ^ 2 = a * ((1 + d * x * c⁻¹) * ((c + -1 * d * x) * c⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination x ^ 2 * q1
  obtain ⟨hD, hE⟩ := defined_conj (E := E) (s := 2) two_pos ha (by field_simp; ring) k1
    (by grind)
  have k2 : c + d * x = c * (1 + d * x * c⁻¹) := by
    field_simp
  have hn := defined_of_mul_or (E := E) (p := n) (by grind) q2 k2
  have k3 : ((c + -1 * d * x) * c⁻¹) = c * a⁻¹ * (a * c⁻¹ + b * x * d⁻¹) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hV : (∃ j : ℤ, p = j) ∨ 0 < c * a⁻¹ := by
    rcases ha with h | h
    · exact .inl h
    · exact hk1.imp id fun h1 => mul_pos h1 (inv_pos.2 h)
  have hv := defined_of_mul_or (E := E) hE hV k3
  exact ⟨hn, hD, hE, hv⟩

theorem rule22_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule22.conditions rule22.body rule22.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule22] at hc'
  simp only [rule22, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule22] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule22]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule22] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := ((-1) * (env "d")) * ((env "c"))⁻¹) (by grind)).const_add
        ((env "c") * ((env "c"))⁻¹)).congr fun v => by
      slope_values [rule22]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule22] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "b") * ((env "d"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "c"))⁻¹))).congr fun v => by
      slope_values [rule22]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule22.heads]) rule22_cut (.inl rfl)
    fun E => rule22_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule22]))

theorem rule23_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule23.conditions rule23.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.var "n")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1))))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule23.conditions F' rule23.result rule23.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule23] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (c + (d * x)) = c * ((1 + ((d * x) * (c)⁻¹))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := n) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc0 (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.combo L.pow (u := c) (p := n) (q := n) 1 0 (-1) ((n + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  rw [sg0]
  simp only [se0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (c)⁻¹) + ((b * (d)⁻¹) * x)) = ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + ((d * x) * (c)⁻¹))) (p) (P.pow ((1 + ((d * x) * (c)⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (n) := by grind
  have v01 : PowerValue P ((1 + ((d * x) * (c)⁻¹))) (n) (P.pow ((1 + ((d * x) * (c)⁻¹))) (n)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerValue.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v01.add L v00).congr (b := (n + p)) (by push_cast; ring)
  have d3 := v01.1
  have dv10 : P.powDefined (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerValue P (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)
      (P.pow (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  obtain ⟨d4, w4⟩ := ((PowerValue.int L v10n (1)).add L v10).congr (b := (p + 1))
      (by push_cast; ring)
  have d5 := v10.1
  have g_c : c ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_d : d ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : (a + (b * (x) ^ 2)) = (c) * ((1 + ((d * x) * (c)⁻¹))) *
      (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) := by
    first | done | linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((c * d))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((a + (b * (x) ^ 2))) (p) (P.pow ((a + (b * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  obtain ⟨d7, w7⟩ := ((PowerValue.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((b * (2 * x ^ 1 * 1))) * ((a + (b * (x) ^ 2)))⁻¹ = (((d * 1) * (c)⁻¹)) *
      ((1 + ((d * x) * (c)⁻¹)))⁻¹ + (((b * 1) * (d)⁻¹)) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹)))⁻¹ :=
      slope_of_product (k := c) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) ((-1) * ((c * d))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((p + 1)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (b * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w7 ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) = v1b at *
    try simp only [w1, w2, w4, w7, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v0b (n) = yv1 at *
    try generalize P.pow v1b (p) = yv2 at *
    try generalize P.pow u0b (p) = yv3 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real := by
  refine ⟨by simp [Supported, rule23.heads], fun E _ => rule23_holdsF (Laws.realWith E)
      (PowerIdentities.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule23] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q3.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [rule23] at h
      exact h)
  have hk2 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "a" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => h.imp (fun h => by
      have h := positive_of_defined h
      slope_values [rule23] at h
      exact h) id
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have hQ : (PowerExt.realWith E).powDefined (a + b * x ^ 2) p := by grind
  have hU : (PowerExt.realWith E).powDefined (c + d * x) n := by grind
  have k1 : a + b * x ^ 2 = c * ((1 + d * x * c⁻¹) * (a * c⁻¹ + b * x * d⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have k2 : c + d * x = c * (1 + d * x * c⁻¹) := by
    field_simp
  have k3 : (1 + d * x * c⁻¹) + c * a⁻¹ * (a * c⁻¹ + b * x * d⁻¹) = 2 := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hn := defined_of_mul_or (E := E) (p := n) hU q2 k2
  have hz : ∀ j : ℤ, p = j → (PowerExt.realWith E).powDefined (1 + d * x * c⁻¹) p ∧
      (PowerExt.realWith E).powDefined (a * c⁻¹ + b * x * d⁻¹) p := fun j hj => by
    have h0 := right_ne_zero_of_mul (k1 ▸ (Laws.realWith E).pow.ne_zero _ _ hQ)
    exact ⟨.inr ⟨left_ne_zero_of_mul h0, j, hj⟩, .inr ⟨right_ne_zero_of_mul h0, j, hj⟩⟩
  have hDV : (PowerExt.realWith E).powDefined (1 + d * x * c⁻¹) p ∧ (PowerExt.realWith E).powDefined
      (a * c⁻¹ + b * x * d⁻¹) p := by
    rcases hQ with h | ⟨-, j, hj⟩
    · rcases hk1 with ⟨j, hj⟩ | c0
      · exact hz j hj
      · rcases mul_pos_iff.1 ((mul_pos_iff_of_pos_left c0).1 (k1 ▸ h)) with ⟨u, v⟩ | ⟨u, v⟩
        · exact ⟨.inl u, .inl v⟩
        · rcases hk2 with ⟨j, hj⟩ | a0 | h2
          · exact hz j hj
          · have := mul_neg_of_pos_of_neg (mul_pos c0 (inv_pos.2 a0)) v
            linarith
          · rcases hU with h3 | ⟨-, h3⟩
            · have := mul_neg_of_pos_of_neg c0 u
              linarith
            · exact absurd h3 h2
    · exact hz j hj
  exact ⟨hn, hDV.1, hDV.2⟩

theorem rule23_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule23.conditions rule23.body rule23.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule23] at hc'
  simp only [rule23, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule23] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule23]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule23] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "b") * ((env "d"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "c"))⁻¹))).congr fun v => by
      slope_values [rule23]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23.heads]) rule23_cut (.inl rfl)
    fun E => rule23_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule23]))

/-- The integrand needs `a + b x² > 0`, and the result has an even root of `-a - b x²`. -/
theorem rule51_no_common_real_domain : rule51.NoCommonRealDomain rule51.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, -⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rule51])]; simp [rule51]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule51])]; simp [rule51]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule51])]; simp [rule51]
  simp only [rule51] at hF hR
  simp only [DefinedF, evalF, ha, hb, hx, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR
  have h4 (k : ℤ) : (4 : ℝ)⁻¹ ≠ k := fun h => by
    have h1 : 0 < k := by exact_mod_cast h ▸ (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)
    have h2 : k < 1 := by exact_mod_cast h ▸ (by norm_num : (4 : ℝ)⁻¹ < (1 : ℝ))
    omega
  simp [Interp.real, Interp.withExt, intValue?_eq, h4] at hF hR
  linarith [hF.1, hR.1]

end OSR.Rubi.S1_1_2_7
