module

public import OSR.Rubi.C4.S4_1_2_1.StatedConstantFactor
public import OSR.Rubi.C4.S4_1_2_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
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
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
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
      slope_values [rule82] at hv ⊢
      try grind,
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
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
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
  · first | linear_combination (1) * (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5 |
      linear_combination (norm := (ring_nf; done)) (1) *
        (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5 |
      (simp only [mul_inv]; linear_combination (1) * (I.root ((c + (d * I.sin ((e + (f * x))))))
        2)⁻¹ * h5)

theorem rule89_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule89.conditions rule89.body rule89.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule89] at hc'
  simp only [rule89, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule89] at hv ⊢
      try grind,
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
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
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
      slope_values [rule78] at hv ⊢
      try grind,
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
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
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
  · first | linear_combination (1) * (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ * h5 |
      linear_combination (norm := (ring_nf; done)) (1) *
        (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ * h5 |
      (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * I.sin ((e + (f * x))))))
        2)⁻¹ * h5)

theorem rule87_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule87.conditions rule87.body rule87.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule87] at hc'
  simp only [rule87, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule87] at hv ⊢
      try grind,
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
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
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
    first | (simp_all; done) | exact fun h => kn (by linear_combination h) | exact fun h => kn
      (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first | linear_combination (1) * ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5 |
      linear_combination (norm := (ring_nf; done)) (1) * ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5
        |
      (simp only [mul_inv]; linear_combination (1) * ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5)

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
      try grind,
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

end OSR.Rubi.S4_1_2_1
