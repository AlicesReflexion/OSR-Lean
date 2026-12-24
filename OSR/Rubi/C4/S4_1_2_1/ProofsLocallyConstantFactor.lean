module

public import OSR.Rubi.C4.S4_1_2_1.StatedConstantFactor
public import OSR.Rubi.C4.S4_1_2_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Rubi section 4.1.2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
        rule4.body) rule4.result rule4.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule4] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨u0, h1, h2, h3⟩ := hF
  have s := L.fn.sq (e + f * x)
  have r1 := L.root_sq _ h1
  have r2 := L.root_sq _ h2
  have k : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  have n1 := L.root_ne h1 u0
  have n2 := L.of_root_ne h2 h3
  have w0 : I.cos (e + f * x) ≠ 0 := by grind
  have l := conjugate_slope (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) u0 n2 w0 k (by grind)
  refine ⟨by grind, by grind, by grind, ?_⟩
  generalize I.root (a + b * I.sin (e + f * x)) 2 = X1 at *
  generalize I.root (c + d * I.sin (e + f * x)) 2 = X2 at *
  generalize a + b * I.sin (e + f * x) = U at *
  generalize c + d * I.sin (e + f * x) = V at *
  rw [show a * c * I.cos (e + f * x) * (X1 * X2)⁻¹ * (I.cos (e + f * x) * V⁻¹) =
    a * c * I.cos (e + f * x) ^ 2 * (X1 * X2 * V)⁻¹ by field_simp, ← k]
  subst r1
  field_simp
  simp

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.realWith E)
    (by decide) (by decide) (by decide) (by decide)
    fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))⟩,
    (rule4_holdsF (Laws.realWith E)).away_one _⟩⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.complexWith E)
    (by decide) (by decide) (by decide) (by decide)
    fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))⟩,
    (rule4_holdsF (Laws.complexWith E)).away_one _⟩⟩

theorem rule82_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule82.conditions rule82.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "d")) (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule82.conditions F' rule82.result rule82.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule82] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (c + (d * I.sin ((e + (f * x))))) = ((-1)) *
      ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * I.sin ((e + (f * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * I.sin ((e + (f * x)))))) 2 := by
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
  have h5 : I.root ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) 2 *
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ *
      (I.root ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) 2)⁻¹ =
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * d) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (I.root ((a + (b * I.sin ((e + (f * x)))))) 2) * h5

theorem rule82_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule82.conditions rule82.body rule82.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule82] at hc'
  simp only [rule82, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule82] at hv ⊢,
      (((varies_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "d"))) (by
      slope_values [rule82] at hc
      grind)).const_add (((-1) * (env "c")))).congr fun v => by
      slope_values [rule82] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule82_v2fractional_complex : CRule.HoldsFX rule82.heads rule82 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule82.heads]) rule82_cut (.inl rfl)
    fun E => rule82_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule82]))

theorem rule89_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule89.conditions rule89.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule89.conditions F' rule89.result rule89.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule89] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * I.sin ((e + (f * x))))) = ((-1)) *
      ((((-1) * a) + (((-1) * b) * I.sin ((e + (f * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * I.sin ((e + (f * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * I.sin ((e + (f * x)))))) 2 := by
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
  have h5 : I.root ((((-1) * a) + (((-1) * b) * I.sin ((e + (f * x)))))) 2 *
      (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ *
      (I.root ((((-1) * a) + (((-1) * b) * I.sin ((e + (f * x)))))) 2)⁻¹ =
      (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (b * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * b) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) *
            (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((c + (d * I.sin ((e + (f * x))))))
            2)⁻¹ * h5)

theorem rule89_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule89.conditions rule89.body rule89.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule89] at hc'
  simp only [rule89, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule89] at hv ⊢,
      (((varies_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "b"))) (by
      slope_values [rule89] at hc
      grind)).const_add (((-1) * (env "a")))).congr fun v => by
      slope_values [rule89] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule89_v2fractional_complex : CRule.HoldsFX rule89.heads rule89 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule89.heads]) rule89_cut (.inl rfl)
    fun E => rule89_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule89]))

theorem rule78_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule78.conditions rule78.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" rule78.conditions F' rule78.result rule78.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule78] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (b * I.sin ((e + (f * x)))) = ((-1)) * ((((-1) * b) * I.sin ((e + (f * x))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (b * I.sin ((e + (f * x)))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((b * I.sin ((e + (f * x))))) 2 := by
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
  have h5 : I.root ((b * I.sin ((e + (f * x))))) 2 * (I.root ((((-1) * b) * I.sin ((e + (f * x)))))
      2)⁻¹ * I.root ((((-1) * b) * I.sin ((e + (f * x))))) 2 = I.root ((b * I.sin ((e + (f * x)))))
      2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := ratio_slope (u' := (b * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * b) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5

theorem rule78_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule78.conditions rule78.body rule78.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule78] at hc'
  simp only [rule78, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule78] at hv ⊢,
      (((varies_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "b"))) (by
      slope_values [rule78] at hc
      grind)).const_add (0)).congr fun v => by
      slope_values [rule78] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule78_v2fractional_complex : CRule.HoldsFX rule78.heads rule78 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule78.heads]) rule78_cut (.inl rfl)
    fun E => rule78_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule78]))

theorem rule87_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule87.conditions rule87.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" rule87.conditions F' rule87.result rule87.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule87] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (d * I.sin ((e + (f * x)))) = ((-1)) * ((((-1) * d) * I.sin ((e + (f * x))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d * I.sin ((e + (f * x)))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((d * I.sin ((e + (f * x))))) 2 := by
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
  have h5 : I.root ((((-1) * d) * I.sin ((e + (f * x))))) 2 *
      (I.root ((d * I.sin ((e + (f * x))))) 2)⁻¹ * (I.root ((((-1) * d) * I.sin ((e + (f * x)))))
      2)⁻¹ = (I.root ((d * I.sin ((e + (f * x))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * d) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) *
            (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * I.sin ((e + (f * x))))))
            2)⁻¹ * h5)

theorem rule87_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule87.conditions rule87.body rule87.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule87] at hc'
  simp only [rule87, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule87] at hv ⊢,
      (((varies_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "d"))) (by
      slope_values [rule87] at hc
      grind)).const_add (0)).congr fun v => by
      slope_values [rule87] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule87_v2fractional_complex : CRule.HoldsFX rule87.heads rule87 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule87.heads]) rule87_cut (.inl rfl)
    fun E => rule87_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule87]))

theorem rule75_source_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr}
    (hB : Bases I P rule75_source.conditions rule75_source.body F'
      [((.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .add (.var "c") (.var "d")) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.var "d")) (.int (-1))))
        (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule75_source.conditions F' rule75_source.result
      rule75_source.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule75_source] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
      "osrIntegral1" = osrIntegral1 at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : ((c + d) : 𝕜) ≠ 0 := by simp_all
  have e0 : (c + (d * I.sin ((e + (f * x))))) = ((c + d)) *
      (((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * I.sin ((e + (f * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((c + (d * I.sin ((e + (f * x))))) * ((c + d))⁻¹) =
      ((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * I.sin ((e + (f * x))))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * I.sin ((e + (f * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * I.sin ((e + (f * x)))))) 2 := by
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
  have h5 : I.root (((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * I.sin ((e + (f * x)))))) 2 *
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ *
      (I.root (((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * I.sin ((e + (f * x)))))) 2)⁻¹ =
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * (I.cos (e + (f * x)) * (f * 1))))
      (v' := ((d * (I.cos (e + (f * x)) * (f * 1))) * ((c + d))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (c + d) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((a + (b * I.sin ((e + (f * x))))))⁻¹ *
            h5
      | (simp only [mul_inv]; linear_combination (1) * ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5)

theorem rule75_source_v2fractional_real : CRule.HoldsFX rule75_source.heads rule75_source .real :=
    by
  refine ⟨by simp [Supported, rule75_source.heads], fun E _ => rule75_source_holdsF
      (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule75_source] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (env "c" + env "d") := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule75_source] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
      "osrIntegral1" = osrIntegral1 at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (c + (d * (Interp.real.withExt E).sin ((e + (f * x))))) = ((c + d)) *
      (((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * (Interp.real.withExt E).sin ((e + (f * x)))))) :=
      by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * (Interp.real.withExt E).sin ((e + (f * x))))) ≠ 0 := L.of_root_ne (by grind)
      (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule75_source_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E)
    "x"
    rule75_source.conditions rule75_source.body rule75_source.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule75_source] at hc'
  simp only [rule75_source, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule75_source] at hv ⊢
      grind,
      (((varies_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((env "d") * (((env "c") + (env "d")))⁻¹)) (by
      slope_values [rule75_source] at hc
      grind)).const_add (((env "c") * (((env "c") + (env "d")))⁻¹))).congr fun v => by
      slope_values [rule75_source] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule75_source_v2fractional_complex : CRule.HoldsFX rule75_source.heads rule75_source
    .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule75_source.heads]) rule75_source_cut
      (.inl rfl)
    fun E => rule75_source_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [rule75_source]))

theorem rule103_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule103.conditions rule103.body F'
      [((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "n")),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule103.conditions F' rule103.result rule103.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule103] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨h1, d1, h2⟩ := hF
  have s0 := L.pow.ne_zero _ _ z1
  have b0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h2
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  have D := FnDeriv.csc L.fn d1 rfl
  have l := product_slope n s0 a0 (z := d + c * (I.sin (e + f * x))) (by
      rw [L.fn.csc_eq]
      field_simp
      ring)
    (u' := (I.cos (e + f * x)) * f) (v' := d * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := c * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  field_simp

theorem rule103_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule103.conditions rule103.body rule103.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule103] at hc'
  simp only [rule103, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule103] at hv ⊢
      try grind,
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule103]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule103] at hv ⊢
      try grind,
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rule103]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule103_v2fractional_complex : CRule.HoldsFX rule103.heads rule103 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule103.heads]) rule103_cut (.inl rfl)
    fun E => rule103_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule103]))

theorem rule104_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule104.conditions rule104.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "n")),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .cos
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule104.conditions F' rule104.result rule104.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule104] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨h1, d1, h2⟩ := hF
  have s0 := L.pow.ne_zero _ _ z1
  have b0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h2
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  have D := FnDeriv.sec L.fn d1 rfl
  have l := product_slope n s0 a0 (z := d + c * (I.cos (e + f * x))) (by
      rw [L.fn.sec_eq]
      field_simp
      ring)
    (u' := -(I.sin (e + f * x)) * f) (v' := d * ((I.fn .sec (e + f * x)) * (I.tan (e + f * x)) * f))
      (z' := c * (-(I.sin (e + f * x)) * f)) (by
      rw [L.fn.sec_eq, L.fn.tan_eq]
      field_simp
      ring)
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  field_simp

theorem rule104_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule104.conditions rule104.body rule104.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule104] at hc'
  simp only [rule104, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule104] at hv ⊢
      try grind,
      ((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule104]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule104] at hv ⊢
      try grind,
      (((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rule104]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule104_v2fractional_complex : CRule.HoldsFX rule104.heads rule104 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule104.heads]) rule104_cut (.inl rfl)
    fun E => rule104_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule104]))

theorem rule12_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule12.conditions rule12.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.app2 .mul (.int 2) (.var "m"))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule12.conditions F' rule12.result rule12.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule12] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨⟨k0, j, hj⟩, q1, q2, f0, a0, b0, c0, d0⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨h1, h2⟩ := hF
  generalize I.ext.fn "k" [m] = K at *
  subst hj
  have s := L.fn.sq (e + f * x)
  have q3 : a * c + b * d = 0 := mul_left_cancel₀ a0 (by linear_combination c * q2 + b * q1)
  have eq : (a + b * (I.sin (e + f * x))) * (c + d * (I.sin (e + f * x))) = a * c *
      (I.cos (e + f * x)) ^ 2 := by
    linear_combination (I.sin (e + f * x)) * q1 + (I.sin (e + f * x)) ^ 2 * q3 - a * c * s
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, e1⟩ := L.conjugate_square (K := (j : 𝕜)) rfl h1 z2
    (w := (I.cos (e + f * x))) (c := a * c) (fun _ => z1) (by simp [*]) (by
      first | exact eq | (rw [eq]; field_simp))
  have w1 : (I.cos (e + f * x)) ≠ 0 := by simp_all
  have l := product_slope (m + -1 * (j : 𝕜)) u0 v0 eq.symm (u' := b * ((I.cos (e + f * x)) * f))
    (v' := d * ((I.cos (e + f * x)) * f)) (z' := a * c *
      (2 * (I.cos (e + f * x)) * (-(I.sin (e + f * x)) * f))) (by
      linear_combination -(I.cos (e + f * x)) * f * q1 - 2 * (I.cos (e + f * x)) *
        (I.sin (e + f * x)) * f * q3)
  have l2 : a * c * (2 * (I.cos (e + f * x)) * (-(I.sin (e + f * x)) * f)) *
      (a * c * (I.cos (e + f * x)) ^ 2)⁻¹ =
      2 * (-(I.sin (e + f * x)) * f * ((I.cos (e + f * x)))⁻¹) := by field_simp
  rw [l2] at l
  obtain ⟨d5, e2⟩ := L.alg.combo L.pow 1 (-1) 0 (n + -1 * m) h2 z2 (by push_cast; ring)
  have i1 := L.pow.int_defined a j a0
  have i2 := L.pow.int_defined c j c0
  have n1 := L.alg.ne_zero _ _ d4
  have n2 := L.alg.ne_zero _ _ z2
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [mul_zpow] at e1
  rw [e2, L.pow.pow_int, L.pow.pow_int]
  simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
  generalize P.pow ((I.cos (e + f * x))) (2 * (m + -1 * (j : 𝕜))) = X1 at *
  generalize P.pow ((I.cos (e + f * x))) (2 * m) = X2 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) (m + -1 * (j : 𝕜)) = X3 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) m = X4 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) n = X5 at *
  generalize P.pow (a + b * (I.sin (e + f * x))) (m + -1 * (j : 𝕜)) = X6 at *
  generalize P.pow (a + b * (I.sin (e + f * x))) m = X7 at *
  field_simp
  linear_combination X5 * e1

theorem rule12_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule12.conditions rule12.body rule12.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule12] at hc'
  simp only [rule12, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule12] at hv ⊢
      try grind,
      ((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule12]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule12] at hv ⊢
      try grind,
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rule12]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule12.heads]) rule12_cut (.inl rfl)
    fun E => rule12_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule12]))

end OSR.Rubi.S4_1_2_1
