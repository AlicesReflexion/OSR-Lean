module

public import OSR.Rubi.C5.S5_3_4.Proofs29
public import OSR.Toolkit.ArctanByParts
public import OSR.Toolkit.ArctanLogarithm

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: rules whose result contains the imaginary unit, over ℂ off the branch cuts -/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The derivative of `(a + b arctan w)^(p + 1)`. -/
theorem hasDerivAt_pow_arctan_succ (L : Laws I P) (A : ArctanCalc I) {w : 𝕜 → 𝕜} {w' a b p t : 𝕜} (hw : HasDerivAt w w' t)
    (hA : I.arctanDefined (w t)) (hP : P.powDefined (a + b * I.arctan (w t)) p) :
    P.powDefined (a + b * I.arctan (w t)) (p + 1) ∧ 1 + w t ^ 2 ≠ 0 ∧
      HasDerivAt (fun v => P.pow (a + b * I.arctan (w v)) (p + 1))
        ((p + 1) * P.pow (a + b * I.arctan (w t)) p * (b * ((1 + w t ^ 2)⁻¹ * w'))) t := by
  have h := (L.dom_add_one (u := a + b * I.arctan (w t)) (p := p)).2 hP
  obtain ⟨-, h2, h3⟩ := hasDerivAt_pow_arctan L A hw hA h
  exact ⟨h, h2, by rwa [show p + 1 + -1 = p by ring] at h3⟩

/-- `1 + u² = (i + u) (-i + u) = (i - u) (-i - u)`. -/
theorem i_add_ne_zero {u : ℂ} (h : 1 + u ^ 2 ≠ 0) : Complex.I + u ≠ 0 ∧ Complex.I - u ≠ 0 :=
  ⟨fun h0 => h (by linear_combination (u - Complex.I) * h0 + Complex.I_sq),
    fun h0 => h (by linear_combination -(u + Complex.I) * h0 + Complex.I_sq)⟩

theorem i_add_inv {u : ℂ} (h : 1 + u ^ 2 ≠ 0) : (Complex.I + u)⁻¹ = (-Complex.I + u) * (1 + u ^ 2)⁻¹ ∧
    (Complex.I - u)⁻¹ = (-Complex.I - u) * (1 + u ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := i_add_ne_zero h
  constructor <;> rw [eq_mul_inv_iff_mul_eq₀ h]
  · rw [inv_mul_eq_iff_eq_mul₀ h1]
    linear_combination Complex.I_sq
  · rw [inv_mul_eq_iff_eq_mul₀ h2]
    linear_combination Complex.I_sq

/-- Off the branch cut of the arctangent. -/
theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule57.heads, Heads.imaginaryUnit])
    (fun E _ env _ => cutThin_arctan _ env (by simp)) fun E hE env hc t hF => ?_
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule57.heads) (by simp [rule57.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have ht := hF.self_of_nhds
  simp only [rule57, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨e0, p1, b0, c0⟩ := hc
  obtain ⟨⟨⟨hA, hP⟩, h1⟩, -⟩ := ht
  have hw := hasDerivAt_mul_const_left (env "c") t
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by rw [e0]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  have g4 : 1 + (env "c" * t) ^ 2 ≠ 0 := right_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_pow_arctan_succ L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨n1, n2⟩ := i_add_ne_zero g4
  have n3 : Complex.I + -1 * env "c" * t ≠ 0 := by
    rw [show Complex.I + -1 * env "c" * t = Complex.I - env "c" * t by ring]
    exact n2
  have e2 : (Complex.I + -1 * env "c" * t)⁻¹ = (-Complex.I - env "c" * t) * (1 + (env "c" * t) ^ 2)⁻¹ := by
    rw [show Complex.I + -1 * env "c" * t = Complex.I - env "c" * t by ring]
    exact (i_add_inv g4).2
  have q1 : env "e" ≠ 0 := e0 ▸ mul_ne_zero (pow_ne_zero 2 c0) d0
  have q2 : env "c" * env "d" ≠ 0 := mul_ne_zero c0 d0
  have q4 : env "b" * env "e" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero b0 q1) p1
  refine ⟨_, fun _ => -1 * 1 * (env "c" * env "d")⁻¹, _, fun v z => rfl, (g3.const_mul (-1 * Complex.I)).mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (offLogPower E).pow (env "a" + env "b" * (offLog E).arctan (env "c" * t)) (env "p") = V
  rw [e2, eU, e0]
  field_simp
  ring

/-- Off the branch cut of the arctangent. -/
theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule58.heads, Heads.imaginaryUnit])
    (fun E _ env _ => cutThin_arccot (by decide) env (by simp)) fun E hE env hc t hF => ?_
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule58.heads) (by simp [rule58.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have ht := hF.self_of_nhds
  simp only [rule58, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨e0, p1, b0⟩ := hc
  obtain ⟨⟨⟨⟨q0, hA⟩, hP⟩, h1⟩, -⟩ := ht
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have t0 : t ≠ 0 := right_ne_zero_of_mul q0
  have hw := (hasDerivAt_mul_const_left (env "c") t).fun_inv q0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by rw [e0]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  have g4 : 1 + (env "c" * t) ^ 2 ≠ 0 := right_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_pow_arctan_succ L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨n1, n2⟩ := i_add_ne_zero g4
  have e1 : 1 + (env "c" * t)⁻¹ ^ 2 = (1 + (env "c" * t) ^ 2) * ((env "c" * t) ^ 2)⁻¹ := by
    field_simp
    ring
  have n3 : Complex.I + -1 * env "c" * t ≠ 0 := by
    rw [show Complex.I + -1 * env "c" * t = Complex.I - env "c" * t by ring]
    exact n2
  have e2 : (Complex.I + -1 * env "c" * t)⁻¹ = (-Complex.I - env "c" * t) * (1 + (env "c" * t) ^ 2)⁻¹ := by
    rw [show Complex.I + -1 * env "c" * t = Complex.I - env "c" * t by ring]
    exact (i_add_inv g4).2
  have q1 : env "e" ≠ 0 := e0 ▸ mul_ne_zero (pow_ne_zero 2 c0) d0
  have q2 : env "c" * env "d" ≠ 0 := mul_ne_zero c0 d0
  have q4 : env "b" * env "e" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero b0 q1) p1
  refine ⟨_, fun _ => -1 * 1 * (env "c" * env "d")⁻¹, _, fun v z => rfl, (g3.const_mul (Complex.I)).mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (offLogPower E).pow (env "a" + env "b" * (offLog E).arctan ((env "c" * t)⁻¹)) (env "p") = V
  rw [e1, e2, eU, e0]
  field_simp
  ring

/-- Off the branch cut of the arctangent. -/
theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule61.heads, Heads.imaginaryUnit])
    (fun E _ env _ => cutThin_arctan _ env (by simp)) fun E hE env hc t hF => ?_
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule61.heads) (by simp [rule61.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have ht := hF.self_of_nhds
  simp only [rule61, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨e0, p1, b0⟩ := hc
  obtain ⟨⟨⟨hA, hP⟩, h0⟩, -⟩ := ht
  have h1 := right_ne_zero_of_mul h0
  have t0 := left_ne_zero_of_mul h0
  have hw := hasDerivAt_mul_const_left (env "c") t
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by rw [e0]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  have g4 : 1 + (env "c" * t) ^ 2 ≠ 0 := right_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_pow_arctan_succ L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨n1, n2⟩ := i_add_ne_zero g4
  have e2 : (Complex.I + env "c" * t)⁻¹ = (-Complex.I + env "c" * t) * (1 + (env "c" * t) ^ 2)⁻¹ :=
    (i_add_inv g4).1
  have q3 : t * (Complex.I + env "c" * t) ≠ 0 := mul_ne_zero t0 n1
  have q4 : env "b" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero b0 d0) p1
  refine ⟨_, fun _ => Complex.I * (env "d")⁻¹, _, fun v z => rfl, (g3.const_mul (-1 * Complex.I)).mul_const (env "b" * env "d" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (offLogPower E).pow (env "a" + env "b" * (offLog E).arctan (env "c" * t)) (env "p") = V
  rw [mul_inv t, e2, eU]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Off the branch cut of the arctangent. -/
theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule62.heads, Heads.imaginaryUnit])
    (fun E _ env _ => cutThin_arccot (by decide) env (by simp)) fun E hE env hc t hF => ?_
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule62.heads) (by simp [rule62.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have ht := hF.self_of_nhds
  simp only [rule62, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨e0, p1, b0⟩ := hc
  obtain ⟨⟨⟨⟨q0, hA⟩, hP⟩, h0⟩, -⟩ := ht
  have h1 := right_ne_zero_of_mul h0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have t0 : t ≠ 0 := right_ne_zero_of_mul q0
  have hw := (hasDerivAt_mul_const_left (env "c") t).fun_inv q0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by rw [e0]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  have g4 : 1 + (env "c" * t) ^ 2 ≠ 0 := right_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_pow_arctan_succ L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨n1, n2⟩ := i_add_ne_zero g4
  have e1 : 1 + (env "c" * t)⁻¹ ^ 2 = (1 + (env "c" * t) ^ 2) * ((env "c" * t) ^ 2)⁻¹ := by
    field_simp
    ring
  have e2 : (Complex.I + env "c" * t)⁻¹ = (-Complex.I + env "c" * t) * (1 + (env "c" * t) ^ 2)⁻¹ :=
    (i_add_inv g4).1
  have q3 : t * (Complex.I + env "c" * t) ≠ 0 := mul_ne_zero t0 n1
  have q4 : env "b" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero b0 d0) p1
  refine ⟨_, fun _ => Complex.I * (env "d")⁻¹, _, fun v z => rfl, (g3.const_mul (Complex.I)).mul_const (env "b" * env "d" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (offLogPower E).pow (env "a" + env "b" * (offLog E).arctan ((env "c" * t)⁻¹)) (env "p") = V
  rw [e1, mul_inv t, e2, eU]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

end OSR.Rubi.S5_3_4
