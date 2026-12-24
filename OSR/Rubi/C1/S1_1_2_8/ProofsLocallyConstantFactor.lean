module

public import OSR.Rubi.C1.S1_1_2_8.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.NoCommonDomain
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.2.8: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule42_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule42.conditions rule42.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule42.conditions F' rule42.result rule42.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule42] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (e : 𝕜) ≠ 0 := by simp_all
  have e0 : (e * x) = (e) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (e * x) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((e * x)) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root (x) 2 * (I.root ((e * x)) 2)⁻¹ * (I.root (x) 2)⁻¹ = (I.root ((e * x)) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (e * 1)) (v' := 1) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination ((f + (g * x))) * (I.root ((a + (c * (x) ^ 2))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) ((f + (g * x))) *
            (I.root ((a + (c * (x) ^ 2))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination ((f + (g * x))) *
            (I.root ((a + (c * (x) ^ 2))) 2)⁻¹ * h5)

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real := by
  refine ⟨by simp [Supported, rule42.heads], fun E _ => rule42_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule42] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule42] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : (e * x) = (e) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (e * x) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule42_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule42.conditions rule42.body rule42.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule42] at hc'
  simp only [rule42, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule42] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule42] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule42.heads]) rule42_cut (.inl rfl)
    fun E => rule42_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule42]))

theorem rule86_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule86.conditions rule86.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))),
        (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule86.conditions F' rule86.result rule86.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule86] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = ((-1)) * ((((-1) * a) + (((-1) * b) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * (x) ^ 2)) (3 * (4)⁻¹) := by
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
      (have nq := not_integer (x := ((3 * (4)⁻¹) : 𝕜)) 3 4 (by decide) (by norm_num); have pd :=
        @Laws.defined_of_or 𝕜 _ I P; grind)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2))) ((3 * (4)⁻¹)) *
      (P.pow ((a + (b * (x) ^ 2))) ((3 * (4)⁻¹)))⁻¹ * (P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2)))
      ((3 * (4)⁻¹)))⁻¹ = (P.pow ((a + (b * (x) ^ 2))) ((3 * (4)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := ratio_slope (u' := (b * (2 * x ^ 1 * 1))) (v' := (((-1) * b) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-(3 * (4)⁻¹)) * l
  · first
      | linear_combination (x) * ((c + (d * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (x) * ((c + (d * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (x) * ((c + (d * x)))⁻¹ * h5)

theorem rule86_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule86.conditions rule86.body rule86.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule86] at hc'
  simp only [rule86, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule86] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((-1) * (env "b"))) (by
      slope_values [rule86] at hc
      grind)).const_add (((-1) * (env "a")))).congr fun v => by
      slope_values [rule86] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule86_v2fractional_complex : CRule.HoldsFX rule86.heads rule86 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule86.heads]) rule86_cut (.inl rfl)
    fun E => rule86_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule86]))

theorem rule108_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule108.conditions rule108.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule108.conditions F' rule108.result rule108.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule108] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = (a) * ((1 + ((b * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * (x) ^ 2))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((1 + ((b * (x) ^ 2) * (a)⁻¹))) 2 * (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + ((b * (x) ^ 2) * (a)⁻¹))) 2)⁻¹ = (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (b * (2 * x ^ 1 * 1))) (v' := ((b * (2 * x ^ 1 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((e * x)) 2)⁻¹ * ((c + (d * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((e * x)) 2)⁻¹ *
            ((c + (d * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((e * x)) 2)⁻¹ * ((c + (d * x)))⁻¹ *
            h5)

theorem rule108_v2fractional_real : CRule.HoldsFX rule108.heads rule108 .real := by
  refine ⟨by simp [Supported, rule108.heads], fun E _ => rule108_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule108] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule108] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (b * (x) ^ 2)) = (a) * ((1 + ((b * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule108_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule108.conditions rule108.body rule108.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule108] at hc'
  simp only [rule108, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule108] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "b") * ((env "a"))⁻¹) (by
      slope_values [rule108] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule108] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule108_v2fractional_complex : CRule.HoldsFX rule108.heads rule108 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule108.heads]) rule108_cut (.inl rfl)
    fun E => rule108_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule108]))

theorem rule73_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule73.conditions rule73.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.var "p")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.var "p")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))),
        (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule73.conditions F' rule73.result rule73.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule73] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [n] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3, q4, q5, q6⟩ := hc
  subst hj1
  have sc0 : (a + (b * (x) ^ 2)) = a * (((1 + ((d * x) * (c)⁻¹))) *
      ((1 + ((((-1) * d) * x) * (c)⁻¹)))) := by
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
      | grind
  obtain ⟨sk0, sg0⟩ := L.take_conjugates J (a := 1) (z := ((d * x) * (c)⁻¹)) (p := p) (.inr J.one)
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
        | exact q6.imp id And.right) sc0 (by grind) (by grind) (by grind)
  rw [sg0]
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (n) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + ((d * x) * (c)⁻¹))) (n) (P.pow ((1 + ((d * x) * (c)⁻¹))) (n)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (p) := by grind
  have v01 : PowerValue P ((1 + ((d * x) * (c)⁻¹))) (p) (P.pow ((1 + ((d * x) * (c)⁻¹))) (p)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := (v00.add L ((PowerValue.int L v00n j1).zpow L (-1))).congr
      (b := (n + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v00.add L v01).congr (b := (n + p)) (by push_cast; ring)
  have d3 := v01.1
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * x))) (n) (P.pow ((c + (d * x))) (n)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  obtain ⟨d5, w5⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (n + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      slope_ratio u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c51 := L.pow.int_defined (c) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + n)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w5 ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    try simp only [w1, w2, w5, L.pow.pow_int, zpow_neg_one]
    simp only [z01, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, natPow_zpow, inv_pow]
    try generalize P.pow v0b (n) = yv0 at *
    try generalize P.pow v0b (p) = yv1 at *
    try generalize P.pow u0b (n) = yv2 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rule73_v2fractional_real : CRule.HoldsFX rule73.heads rule73 .real := by
  refine ⟨by simp [Supported, rule73.heads], fun E _ => rule73_holdsF (Laws.realWith E)
      (PowerIdentities.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule73] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "n" = j) ∨ 0 < env "c" := by
    obtain ⟨_, q1, q2, q3, q4, q5, q6⟩ := hc
    exact q3.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [rule73] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨_, q1, q2, q3, q4, q5, q6⟩ := hc
  have ha : (∃ j : ℤ, p = j) ∨ 0 < a := q2
  have k1 : a + b * x ^ 2 = a * ((1 + d * x * c⁻¹) * (1 + -1 * d * x * c⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination x ^ 2 * q1
  obtain ⟨hD, hE⟩ := defined_conj (E := E) (s := 2) two_pos ha (by field_simp; ring) k1
    (by grind)
  have k2 : c + d * x = c * (1 + d * x * c⁻¹) := by
    field_simp
  have hn := defined_of_mul_or (E := E) (p := n) (by grind) hk1 k2
  exact ⟨hD, hE, hn⟩

theorem rule73_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule73.conditions rule73.body rule73.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule73] at hc'
  simp only [rule73, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule73] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule73]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule73] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := ((-1) * (env "d")) * ((env "c"))⁻¹) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rule73]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule73_v2fractional_complex : CRule.HoldsFX rule73.heads rule73 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule73.heads]) rule73_cut (.inl rfl)
    fun E => rule73_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule73]))

theorem rule74_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule74.conditions rule74.body F'
      [((.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1))))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule74.conditions F' rule74.result rule74.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule74] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  obtain ⟨hU, hV⟩ := hz
  obtain ⟨⟨hE, hN⟩, hT⟩ := hF
  have em : a * c⁻¹ + b * d⁻¹ * x = a * c⁻¹ + b * x * d⁻¹ := by ring
  rw [em]
  have ev : a + b * x ^ 2 = 1 * (c + d * x) * (a * c⁻¹ + b * x * d⁻¹) := by
    field_simp
    linear_combination -x * q2
  have t0 := L.pow.ne_zero _ _ hT
  have u0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have ej : (a + b * x ^ 2) ^ j = (c + d * x) ^ j * (a * c⁻¹ + b * x * d⁻¹) ^ j := by
    rw [ev, one_mul, mul_zpow]
  obtain ⟨m4, g4⟩ := L.alg.add _ _ _ hN hU
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := slope_of_product (u' := b * (2 * x ^ 1)) (v' := d) (w' := b * d⁻¹) t0 u0 v0 ev (by
      field_simp
      linear_combination -q2)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j u0
    have n4 := zpow_ne_zero j v0
    rw [g1, g2, g3, g4]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (c + d * x) p = y1 at *
    generalize P.pow (a * c⁻¹ + b * x * d⁻¹) p = y2 at *
    generalize (c + d * x) ^ j = y3 at *
    generalize (a * c⁻¹ + b * x * d⁻¹) ^ j = y4 at *
    field_simp

theorem rule74_v2fractional_real : CRule.HoldsFX rule74.heads rule74 .real := by
  refine ⟨by simp [Supported, rule74.heads], fun E _ => rule74_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule74] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "a" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact q3.imp id fun h => h.imp (fun h => by
      have h := positive_of_defined h
      slope_values [rule74] at h
      exact h) id
  have x1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "c" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact q4.imp id fun h => h.imp (fun h => by
      have h := positive_of_defined h
      slope_values [rule74] at h
      exact h) id
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have hN : (PowerExt.realWith E).powDefined (c + d * x) n := by grind
  have hT : (PowerExt.realWith E).powDefined (a + b * x ^ 2) p := by grind
  have ev : a + b * x ^ 2 = (c + d * x) * (a * c⁻¹ + b * x * d⁻¹) := by
    field_simp
    linear_combination -x * q2
  have t0 := ev ▸ L.pow.ne_zero _ _ hT
  have hi : (∃ j : ℤ, p = j) →
      (PowerExt.realWith E).powDefined (c + d * x) p ∧ (PowerExt.realWith E).powDefined
        (a * c⁻¹ + b * x * d⁻¹) p := fun h =>
    ⟨.inr ⟨left_ne_zero_of_mul t0, h⟩, .inr ⟨right_ne_zero_of_mul t0, h⟩⟩
  rcases hT with hT | ⟨-, h⟩
  · rcases hN with hN | ⟨-, hN⟩
    · exact ⟨.inl hN, .inl ((mul_pos_iff_of_pos_left hN).1 (ev ▸ hT))⟩
    · rcases x0 with h | a0 | h
      · exact hi h
      · rcases x1 with h | c0 | h
        · exact hi h
        · obtain ⟨hD, hE⟩ := defined_conj (E := E) (p := p) (U := a + b * x ^ 2) (k := a)
            (D := 1 + d * x * c⁻¹) (F := 1 - d * x * c⁻¹) two_pos (.inr a0) (by ring) (by
              field_simp
              linear_combination x ^ 2 * q2) (.inl hT)
          refine ⟨?_, ?_⟩
          · rw [show c + d * x = c * (1 + d * x * c⁻¹) by field_simp]
            exact defined_mul (.inl c0) hD
          · rw [show a * c⁻¹ + b * x * d⁻¹ = a * c⁻¹ * (1 - d * x * c⁻¹) by
              field_simp
              linear_combination x * q2]
            exact defined_mul (.inl (mul_pos a0 (inv_pos.2 c0))) hE
        · exact absurd hN h
      · exact absurd hN h
  · exact hi h

theorem rule74_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule74.conditions rule74.body rule74.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule74] at hc'
  simp only [rule74, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule74] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v =>
        by
      slope_values [rule74]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule74] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "b") * ((env "d"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "c"))⁻¹))).congr fun v => by
      slope_values [rule74]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule74_v2fractional_complex : CRule.HoldsFX rule74.heads rule74 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule74.heads]) rule74_cut (.inl rfl)
    fun E => rule74_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule74]))

/-- The integrand needs `a + b x² > 0`, and the result has an even root of `-a - b x²`. -/
theorem rule86_no_common_real_domain : rule86.NoCommonRealDomain rule86.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, -⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rule86])]; simp [rule86]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule86])]; simp [rule86]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule86])]; simp [rule86]
  simp only [rule86] at hF hR
  simp only [DefinedF, evalF, ha, hb, hx, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR
  have h4 (k : ℤ) : (3 : ℝ) * 4⁻¹ ≠ k := fun h => by
    have h1 : 0 < k := by exact_mod_cast h ▸ (by norm_num : (0 : ℝ) < (3 : ℝ) * 4⁻¹)
    have h2 : k < 1 := by exact_mod_cast h ▸ (by norm_num : (3 : ℝ) * 4⁻¹ < (1 : ℝ))
    omega
  simp [Interp.real, Interp.withExt, intValue?_eq, h4] at hF hR
  linarith [hF.1, hR.1]

end OSR.Rubi.S1_1_2_8
