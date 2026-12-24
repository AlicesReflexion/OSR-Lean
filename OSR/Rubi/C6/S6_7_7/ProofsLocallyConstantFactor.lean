module

public import OSR.Rubi.C6.S6_7_7.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 6.7.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S6_7_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule9_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule9.conditions rule9.body F'
      [((.app2 .add (.int (-1)) (.app1 .exp (.app2 .mul (.int 2)
        (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule9.conditions F' rule9.result rule9.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule9] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 := L.fn.exp_ne (d + e * x)
  have E1 := L.fn.exp_ne (n * (d + e * x))
  have c := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) ^ 2 := by rw [two_mul, L.fn.exp_add, sq]
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF2
  have v0 := u0
  refine ⟨⟨⟨hF1, hz⟩, E1⟩, ⟨⟨E1, ⟨hf, u0⟩, hF2⟩, w0, hz⟩, ?_, ?_⟩
  · rw [e2] at w0 ⊢
    rw [s] at v0 ⊢
    rw [c]
    clear hB c s e2 h4 h5
    generalize I.exp (d + e * x) = E at *
    generalize I.exp (n * (d + e * x)) = E' at *
    have v1 := left_ne_zero_of_mul v0
    have v2 : E ^ 2 - 1 ≠ 0 := by
      refine fun h => v1 ?_
      field_simp
      linear_combination h
    have w1 : -1 + E ^ 2 = E ^ 2 - 1 := by ring
    have w2 : E - E⁻¹ = (E ^ 2 - 1) * E⁻¹ := by field_simp
    have w3 : E + E⁻¹ = (E ^ 2 + 1) * E⁻¹ := by field_simp
    rw [w1, w2, w3]
    generalize hW : E ^ 2 - 1 = W at *
    have hE : E ^ 2 = W + 1 := by rw [← hW]; ring
    field_simp
    grind
  · generalize P.pow (-1 + I.exp (2 * (d + e * x))) n = X1 at *
    generalize P.pow (I.fn .sinh (d + e * x)) n = X2 at *
    field_simp

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real := by
  refine ⟨by simp [Supported, rule9.heads], fun E _ => rule9_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule9] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 : 0 < (Interp.real.withExt E).exp (d + e * x) := Real.exp_pos _
  have c' := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : (Interp.real.withExt E).exp (2 * (d + e * x)) = (Interp.real.withExt E).exp (d + e * x)
      ^ 2 := by
    rw [two_mul, L.fn.exp_add, sq]
  refine defined_of_eq_mul hx.2.2 (k := (2 * (Interp.real.withExt E).exp (d + e * x))⁻¹)
      (by positivity) ?_
  rw [s, e2]
  field_simp
  ring

theorem rule9_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule9.conditions rule9.body rule9.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule9] at hc'
  simp only [rule9, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rule9], (varies_exp t (-1) (2 * env "d")
      (one_ne_zero) (mul_ne_zero (two_ne_zero) hc'.2.2.2.1)).congr fun v => by
        slope_values [rule9]
        rw [one_mul]; exact congrArg (fun y => -1 + Complex.exp y) (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule9.heads]) rule9_cut (.inl rfl)
    fun E => rule9_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule9]))

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule10.conditions rule10.body F'
      [((.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.int 2)
        (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule10.conditions F' rule10.result rule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule10] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 := L.fn.exp_ne (d + e * x)
  have E1 := L.fn.exp_ne (n * (d + e * x))
  have c := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) ^ 2 := by rw [two_mul, L.fn.exp_add, sq]
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF2
  have v0 := u0
  refine ⟨⟨⟨hF1, hz⟩, E1⟩, ⟨⟨E1, ⟨hf, u0⟩, hF2⟩, w0, hz⟩, ?_, ?_⟩
  · rw [e2] at w0 ⊢
    rw [c] at v0 ⊢
    rw [s]
    clear hB c s e2 h4 h5
    generalize I.exp (d + e * x) = E at *
    generalize I.exp (n * (d + e * x)) = E' at *
    have v1 := left_ne_zero_of_mul v0
    have v2 : E ^ 2 + 1 ≠ 0 := by
      refine fun h => v1 ?_
      field_simp
      linear_combination h
    have w1 : 1 + E ^ 2 = E ^ 2 + 1 := by ring
    have w2 : E - E⁻¹ = (E ^ 2 - 1) * E⁻¹ := by field_simp
    have w3 : E + E⁻¹ = (E ^ 2 + 1) * E⁻¹ := by field_simp
    rw [w1, w2, w3]
    generalize hW : E ^ 2 + 1 = W at *
    have hE : E ^ 2 = W - 1 := by rw [← hW]; ring
    field_simp
    grind
  · generalize P.pow (1 + I.exp (2 * (d + e * x))) n = X1 at *
    generalize P.pow (I.fn .cosh (d + e * x)) n = X2 at *
    field_simp

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real := by
  refine ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule10] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 : 0 < (Interp.real.withExt E).exp (d + e * x) := Real.exp_pos _
  have c' := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : (Interp.real.withExt E).exp (2 * (d + e * x)) = (Interp.real.withExt E).exp (d + e * x)
      ^ 2 := by
    rw [two_mul, L.fn.exp_add, sq]
  refine defined_of_eq_mul hx.2.2 (k := (2 * (Interp.real.withExt E).exp (d + e * x))⁻¹)
      (by positivity) ?_
  rw [c', e2]
  field_simp
  ring

theorem rule10_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule10] at hc'
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rule10], (varies_exp t (1) (2 * env "d")
      (one_ne_zero) (mul_ne_zero (two_ne_zero) hc'.2.2.2.1)).congr fun v => by
        slope_values [rule10]
        rw [one_mul]; exact congrArg (fun y => 1 + Complex.exp y) (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule10.heads]) rule10_cut (.inl rfl)
    fun E => rule10_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule10]))

theorem rule23_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule23.conditions rule23.body F'
      [((.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.int 2)
        (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule23.conditions F' rule23.result rule23.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule23] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 := L.fn.exp_ne (d + e * x)
  have E1 := L.fn.exp_ne (n * (d + e * x))
  have c := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) ^ 2 := by rw [two_mul, L.fn.exp_add, sq]
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF2
  have v0 := L.fn.sech_ne _ hf
  have t := L.fn.tanh_eq (d + e * x)
  refine ⟨⟨hF1, hz, h4⟩, ⟨⟨⟨w0, hz⟩, ⟨hf, u0, .sech L.fn hf rfl⟩, hF2⟩, E1⟩, ?_, ?_⟩
  · rw [t]
    rw [e2] at w0 ⊢
    rw [c] at v0 ⊢
    rw [s]
    clear hB c s e2 h4 h5
    generalize I.exp (d + e * x) = E at *
    generalize I.exp (n * (d + e * x)) = E' at *
    have v1 := left_ne_zero_of_mul v0
    have v2 : E ^ 2 + 1 ≠ 0 := by
      refine fun h => v1 ?_
      field_simp
      linear_combination h
    have w1 : 1 + E ^ 2 = E ^ 2 + 1 := by ring
    have w2 : E - E⁻¹ = (E ^ 2 - 1) * E⁻¹ := by field_simp
    have w3 : E + E⁻¹ = (E ^ 2 + 1) * E⁻¹ := by field_simp
    rw [w1, w2, w3]
    generalize hW : E ^ 2 + 1 = W at *
    have hE : E ^ 2 = W - 1 := by rw [← hW]; ring
    have u2 : I.fn .sech (d + e * x) ≠ 0 := u0
    generalize I.fn .sech (d + e * x) = Y at *
    field_simp
    grind
  · generalize P.pow (1 + I.exp (2 * (d + e * x))) n = X1 at *
    generalize P.pow (I.fn .sech (d + e * x)) n = X2 at *
    field_simp

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real := by
  refine ⟨by simp [Supported, rule23.heads], fun E _ => rule23_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule23] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 : 0 < (Interp.real.withExt E).exp (d + e * x) := Real.exp_pos _
  have c' := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : (Interp.real.withExt E).exp (2 * (d + e * x)) = (Interp.real.withExt E).exp (d + e * x)
      ^ 2 := by
    rw [two_mul, L.fn.exp_add, sq]
  have v0 := L.fn.sech_ne _ hx.2.1
  refine defined_of_mul_eq hx.2.2 (k := 2 * (Interp.real.withExt E).exp (d + e * x)) (by positivity)
      ?_
  rw [c'] at v0
  rw [L.fn.sech_eq, c', e2]
  generalize (Interp.real.withExt E).exp (d + e * x) = E' at *
  field_simp
  ring

theorem rule23_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule23.conditions rule23.body rule23.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule23] at hc'
  simp only [rule23, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rule23], (varies_exp t (1) (2 * env "d")
      (one_ne_zero) (mul_ne_zero (two_ne_zero) hc'.2.2.2.1)).congr fun v => by
        slope_values [rule23]
        rw [one_mul]; exact congrArg (fun y => 1 + Complex.exp y) (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23.heads]) rule23_cut (.inl rfl)
    fun E => rule23_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule23]))

theorem rule24_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule24.conditions rule24.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp
        (.app2 .mul (.int (-2)) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))),
        (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule24.conditions F' rule24.result rule24.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule24] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 := L.fn.exp_ne (d + e * x)
  have E1 := L.fn.exp_ne (-1 * n * (d + e * x))
  have c := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : I.exp (-2 * (d + e * x)) = (I.exp (d + e * x) ^ 2)⁻¹ := by
    rw [show -2 * (d + e * x) = -((d + e * x) + (d + e * x)) by ring, L.fn.exp_neg, L.fn.exp_add,
      sq]
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF2
  have v0 := L.fn.csch_ne _ hf
  have t := L.fn.coth_eq (d + e * x)
  refine ⟨⟨hF1, hz, h4⟩, ⟨⟨⟨w0, hz⟩, ⟨hf, u0, .csch L.fn hf rfl⟩, hF2⟩, E1⟩, ?_, ?_⟩
  · rw [t]
    rw [e2] at w0 ⊢
    rw [s] at v0 ⊢
    rw [c]
    clear hB c s e2 h4 h5
    generalize I.exp (d + e * x) = E at *
    generalize I.exp (-1 * n * (d + e * x)) = E' at *
    have v1 := left_ne_zero_of_mul v0
    have v2 : E ^ 2 - 1 ≠ 0 := by
      refine fun h => v1 ?_
      field_simp
      linear_combination h
    have w1 : 1 + -1 * (E ^ 2)⁻¹ = (E ^ 2 - 1) * (E ^ 2)⁻¹ := by field_simp; ring
    have w2 : E - E⁻¹ = (E ^ 2 - 1) * E⁻¹ := by field_simp
    have w3 : E + E⁻¹ = (E ^ 2 + 1) * E⁻¹ := by field_simp
    rw [w1, w2, w3]
    generalize hW : E ^ 2 - 1 = W at *
    have hE : E ^ 2 = W + 1 := by rw [← hW]; ring
    have u2 : I.fn .csch (d + e * x) ≠ 0 := u0
    generalize I.fn .csch (d + e * x) = Y at *
    field_simp
    grind
  · generalize P.pow (1 + -1 * I.exp (-2 * (d + e * x))) n = X1 at *
    generalize P.pow (I.fn .csch (d + e * x)) n = X2 at *
    generalize I.exp (-1 * n * (d + e * x)) = X3 at *
    field_simp

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real := by
  refine ⟨by simp [Supported, rule24.heads], fun E _ => rule24_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule24] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 : 0 < (Interp.real.withExt E).exp (d + e * x) := Real.exp_pos _
  have c' := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : (Interp.real.withExt E).exp (-2 * (d + e * x)) =
      ((Interp.real.withExt E).exp (d + e * x) ^ 2)⁻¹ := by
    rw [show -2 * (d + e * x) = -((d + e * x) + (d + e * x)) by ring, L.fn.exp_neg, L.fn.exp_add,
      sq]
  have v0 := L.fn.csch_ne _ hx.2.1
  refine defined_of_mul_eq hx.2.2 (k := 2 * ((Interp.real.withExt E).exp (d + e * x))⁻¹)
      (by positivity) ?_
  rw [s] at v0
  rw [L.fn.csch_eq, s, e2]
  generalize (Interp.real.withExt E).exp (d + e * x) = E' at *
  have v1 : E' ^ 2 - 1 ≠ 0 := fun h => v0 (by field_simp; linear_combination h)
  field_simp
  ring

theorem rule24_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule24.conditions rule24.body rule24.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule24] at hc'
  simp only [rule24, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rule24], (varies_exp t (1) (-2 * env "d")
      (neg_ne_zero.2 one_ne_zero) (mul_ne_zero (neg_ne_zero.2 two_ne_zero) hc'.2.2.2.1)).congr fun v
        => by
        slope_values [rule24]
        exact congrArg (fun y => 1 + -1 * Complex.exp y) (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule24.heads]) rule24_cut (.inl rfl)
    fun E => rule24_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule24]))

theorem rule29_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule29.conditions rule29.body F'
      [((.app1 .cosh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF I P "x" rule29.conditions F' rule29.result rule29.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule29] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  obtain ⟨hg, hc⟩ := hc
  obtain rfl : f = g := by linear_combination hg
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have E0 := L.fn.exp_ne (d * 2⁻¹ + e * x * 2⁻¹)
  have e2 : I.exp (d + e * x) = I.exp (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [sq, ← L.fn.exp_add]
    congr 1
    ring
  have q := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  have c : I.fn .cosh (d + e * x) = 2 * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 - 1 := by
    rw [L.fn.cosh_exp, L.fn.cosh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  have s : I.fn .sinh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [L.fn.sinh_exp, L.fn.sinh_exp, L.fn.cosh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  refine ⟨⟨hF1, L.cosh_defined _, hz⟩, ⟨⟨⟨hf, u0⟩, hF2⟩, ⟨L.cosh_defined _, w0⟩, hz⟩, ?_, ?_⟩
  · rw [c] at u0 ⊢
    rw [s]
    generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = C at *
    generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = S at *
    have f0 := hc.2.2.2.1
    rw [show f + f * (2 * C ^ 2 - 1) = 2 * f * C ^ 2 by ring]
    field_simp
    ring
  · generalize P.pow (I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹)) (2 * n) = X1 at *
    field_simp

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real := by
  refine ⟨by simp [Supported, rule29.heads], fun E _ => rule29_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule29] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  exact .inl (Real.cosh_pos _)

theorem rule29_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule29.conditions rule29.body rule29.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule29] at hc'
  simp only [rule29, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by
      slope_values [rule29]
      trivial, (varies_cosh t (env "d" * 2⁻¹)
      (mul_ne_zero hc'.2.2.2.2.2.2.1 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [rule29]
        exact congrArg Complex.cosh (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule29.heads]) rule29_cut (.inl rfl)
    fun E => rule29_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule29]))

end OSR.Rubi.S6_7_7
