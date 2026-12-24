module

public import OSR.Rubi.C5.S5_3_3.Stated
public import OSR.Rubi.C5.S5_3_3.Stated2
public import OSR.Toolkit.ArctanLinear
public import OSR.Toolkit.ArctanPolyLog
public import OSR.Toolkit.ArctanPowers
public import OSR.Toolkit.CutResultSeveral

@[expose] public section

/-!
# Rubi section 5.3.3: powers of `a + b arctan (c x)` over `d + e x`, by parts
-/

namespace OSR.Rubi.S5_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule19_same {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule19] at ht ⊢
  read_rule at ht ⊢
  exact ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by ring⟩

/-- The heads `rule19` uses. -/
def rule19.heads : List HeadSem := []

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_same (Laws.realWith E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_same (Laws.complexWith E)⟩

theorem rule20_same {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule20] at ht ⊢
  read_rule at ht ⊢
  exact ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by ring⟩

/-- The heads `rule20` uses. -/
def rule20.heads : List HeadSem := []

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_same (Laws.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_same (Laws.complexWith E)⟩

/-- The logarithm of `2/(1 + e x/d)`. -/
theorem hasDerivAt_ln_two_over {d e t : ℂ} (d0 : d ≠ 0) (h : d + e * t ≠ 0) (hs : 2 * (1 + e * t * d⁻¹)⁻¹ ∈ Complex.slitPlane) :
    1 + e * t * d⁻¹ ≠ 0 ∧ HasDerivAt (fun v => Complex.log (2 * (1 + e * v * d⁻¹)⁻¹)) (-(e * (d + e * t)⁻¹)) t := by
  have h1 : 1 + e * t * d⁻¹ = (d + e * t) * d⁻¹ := by field_simp
  have h2 : 1 + e * t * d⁻¹ ≠ 0 := h1 ▸ mul_ne_zero h (inv_ne_zero d0)
  have hd : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * 1 * d⁻¹) t :=
    (((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1
  refine ⟨h2, (((hd.fun_inv h2).const_mul 2).clog hs).congr_deriv ?_⟩
  rw [h1]
  field_simp

/-- Both logarithms of 5.3.3 #3 and #4. -/
theorem hasDerivAt_ln_pair {c d e t : ℂ} (h : 1 + c ^ 2 * t ^ 2 ≠ 0) (hk : c ^ 2 * d ^ 2 + e ^ 2 ≠ 0)
    (h1 : 2 * (1 + -1 * Complex.I * c * t)⁻¹ ∈ Complex.slitPlane)
    (h2 : 2 * c * (d + e * t) * ((c * d + Complex.I * e) * (1 + -1 * Complex.I * c * t))⁻¹ ∈ Complex.slitPlane) :
    c * d + Complex.I * e ≠ 0 ∧ 1 + -1 * Complex.I * c * t ≠ 0 ∧ ∃ l₁ l₂ : ℂ,
      HasDerivAt (fun v => Complex.log (2 * (1 + -1 * Complex.I * c * v)⁻¹)) l₁ t ∧
      HasDerivAt (fun v => Complex.log (2 * c * (d + e * v) * ((c * d + Complex.I * e) * (1 + -1 * Complex.I * c * v))⁻¹)) l₂ t ∧
      (c ≠ 0 → d + e * t ≠ 0 → l₂ - l₁ = e * (d + e * t)⁻¹) := by
  have e1 : ∀ v : ℂ, 1 + -1 * Complex.I * c * v = 1 + -(Complex.I * c * v) := fun v => by ring
  simp only [e1] at h1 h2 ⊢
  have h0 := (one_add_I_mul_ne h).1
  have hk' : c * d + Complex.I * e ≠ 0 := fun h => hk (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  exact ⟨hk', h0, _, _, ((arctan_w1 h h0).clog h1).congr_deriv (div_eq_inv_mul _ _),
    ((arctan_w2 h h0 hk').clog h2).congr_deriv (div_eq_inv_mul _ _), fun hc hd => arctan_ln_sub h hk' hc hd⟩

/-- Off the branch cuts of the arctangent. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule1.heads])
    (fun E _ => cutThin_arctan_of_deriv fun env hc t _ => by
      simp only [rule1] at hc
      read_rule at hc ⊢
      have c0 : env "c" ≠ 0 := fun h => hc.2 (by simpa [h] using hc.1)
      exact ⟨_, (hasDerivAt_id' t).const_mul (env "c"), by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    simp only [rule1, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule1, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨hA, hP⟩, x0⟩ := ht
    have e0 : env "e" ≠ 0 := hc.2
    have d0 : env "d" ≠ 0 := fun h => hc.2 (by simpa [h] using hc.1)
    have hs : 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ∈ Complex.slitPlane := by
      have e1 : 1 + env "e" * t * (env "d")⁻¹ = 1 + -(Complex.I * (Complex.I * (env "e" * t * (env "d")⁻¹))) := by
        linear_combination env "e" * t * (env "d")⁻¹ * Complex.I_sq
      have e2 : (Complex.I * (env "e" * t * (env "d")⁻¹)) ^ 2 = (env "c" * t) ^ 2 := by
        field_simp
        linear_combination env "e" ^ 2 * t ^ 2 * Complex.I_sq - t ^ 2 * hc.1
      have e3 : 1 + env "e" * t * (env "d")⁻¹ = (env "d" + env "e" * t) * (env "d")⁻¹ := by field_simp
      rw [e1]
      exact two_div_mem_slitPlane (by rwa [e2]) (e1 ▸ e3 ▸ mul_ne_zero x0 (inv_ne_zero d0))
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have hsq := Complex.slitPlane_ne_zero hcut
    have g3 : HasDerivAt (fun v => (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * v)) (env "p")) _ t :=
      L.deriv_pow (((hasDerivAt_arctan_near hd hcut).const_mul (env "b")).const_add (env "a")) (.inr hP)
    obtain ⟨k1, k2⟩ := hasDerivAt_ln_two_over d0 x0 hs
    have hl : (Interp.complex.withExt E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := Complex.slitPlane_ne_zero hs
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h8 : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * t)) (env "p" + -1) := by
      simpa using L.pow.shift_defined _ _ (-1) hP
    simp only [mul_one]
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => ?_, ((g3.const_mul (-1)).fun_mul k2).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · change _ = _ * (Interp.complex.withExt E).ln _ * _ + _
      ring
    · tauto
    · tauto
    · change _ + (_ * (_ * Complex.log _ * _) + _) = _
      beta_reduce
      rw [mul_pow]
      field_simp
      ring

/-- Off the branch cuts of the arctangent and of the logarithm in the result. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule2.heads])
    (fun E _ => cutThin_cons_of_deriv (cutThin_arctan_inv (by decide) (by decide)) fun env hc t hF => by
      simp only [rule2] at hc hF ⊢
      read_rule at hc hF ⊢
      refine ⟨fun v => -(2 * env "e" * env "d" * ((env "d" + env "e" * v) ^ 2)⁻¹), hF.mono fun v hv => ?_⟩
      have d0 : env "d" ≠ 0 := fun h => hc.2 (by simpa [h] using hc.1)
      have h : env "d" + env "e" * v ≠ 0 := hv.1.2
      have h1 : 1 + env "e" * v * (env "d")⁻¹ = (env "d" + env "e" * v) * (env "d")⁻¹ := by field_simp
      have h2 : 1 + env "e" * v * (env "d")⁻¹ ≠ 0 := h1 ▸ mul_ne_zero h (inv_ne_zero d0)
      have hd : HasDerivAt (fun v => 1 + env "e" * v * (env "d")⁻¹) (env "e" * 1 * (env "d")⁻¹) v :=
        (((hasDerivAt_id' v).const_mul (env "e")).mul_const (env "d")⁻¹).const_add 1
      refine ⟨⟨d0, h2⟩, ((hd.fun_inv h2).const_mul 2).congr_deriv ?_, by simp [hc.2, d0, h]⟩
      rw [h1]
      field_simp) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    simp only [rule2, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule2, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨⟨w0, hA⟩, hP⟩, x0⟩ := ht
    have e0 : env "e" ≠ 0 := hc.2
    have d0 : env "d" ≠ 0 := fun h => hc.2 (by simpa [h] using hc.1)
    have hs := hcut.1
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have hsq := one_add_sq_ne_of_inv w0 (Complex.slitPlane_ne_zero hcut.2)
    have g3 : HasDerivAt (fun v => (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * v)⁻¹) (env "p")) _ t :=
      L.deriv_pow (((hasDerivAt_arctan_inv hd w0 hcut.2).2.const_mul (env "b")).const_add (env "a")) (.inr hP)
    obtain ⟨k1, k2⟩ := hasDerivAt_ln_two_over d0 x0 hs
    have hl : (Interp.complex.withExt E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := Complex.slitPlane_ne_zero hs
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h8 : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * t)⁻¹) (env "p" + -1) := by
      simpa using L.pow.shift_defined _ _ (-1) hP
    simp only [mul_one]
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => ?_, ((g3.const_mul (-1)).fun_mul k2).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · change _ = _ * (Interp.complex.withExt E).ln _ * _ + _
      ring
    · tauto
    · tauto
    · change _ + (_ * (_ * Complex.log _ * _) + _) = _
      beta_reduce
      rw [mul_pow]
      field_simp
      ring

theorem rule3_thin (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule3.heads) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) rule3.x rule3.conditions rule3.body rule3.offCutComplex := by
  have K := PowerCalc.complexWith E
  have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    imaginaryUnit_complex (by simp [rule3.heads]) hE
  refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
  simp [rule3, CondF, DefinedF, evalF, K.pow_two] at hcs hF he
  obtain ⟨hcd, hc, -⟩ := hcs
  obtain ⟨hA, -⟩ := hF
  have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := hA.mono fun v h h1 =>
    one_add_sq_ne h (by linear_combination h1)
  have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
  have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
    linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
  have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
    linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
    (varies_one_add_mul_sq hc).congr fun v => by simp [evalF, K.pow_two]⟩
  refine ⟨h0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, h, hk],
    (Varies.moebius (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
      (c := env "c" * env "d" + Complex.I * env "e")
      (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
      (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
  · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
        (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
      linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
        Complex.I_sq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
      (mul_ne_zero Complex.I_ne_zero hk') h1
  · simp only [evalF, evalArgsF, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
      not_false_eq_true, Function.update_of_ne, String.reduceEq, Int.cast_ofNat,
      Int.cast_one, Int.cast_neg]
    ring_nf

/-- Off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule3.heads, Heads.imaginaryUnit])
    rule3_thin fun E hE env hc t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule3.heads) (by simp [rule3.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule3, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule3, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := ht
    obtain ⟨hk, c0, e0⟩ := hc
    have hsq := Complex.slitPlane_ne_zero hcut.1
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h1 : 2 * (1 + -1 * Complex.I * env "c" * t)⁻¹ ∈ Complex.slitPlane := by
      have e1 : 1 + -1 * Complex.I * env "c" * t = 1 + -(Complex.I * (env "c" * t)) := by ring
      rw [e1]
      exact two_div_mem_slitPlane hcut.1 (by have := (one_add_I_mul_ne h9).1; rwa [mul_assoc] at this)
    have h2 := hcut.2
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have g3 : HasDerivAt (fun v => env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * v)) _ t :=
      ((hasDerivAt_arctan_near hd hcut.1).const_mul (env "b")).const_add (env "a")
    obtain ⟨k0, k1, l₁, l₂, k2, k3, k4⟩ := hasDerivAt_ln_pair h9 hk h1 h2
    have k6 := mul_ne_zero k0 k1
    replace k2 : HasDerivAt (fun v => (Interp.complex.withExt E).ln _) l₁ t := k2
    replace k3 : HasDerivAt (fun v => (Interp.complex.withExt E).ln _) l₂ t := k3
    have k5 : l₂ = l₁ + env "e" * (env "d" + env "e" * t)⁻¹ := by rw [← k4 c0 x0]; ring
    have hl1 : (Interp.complex.withExt E).lnDefined (2 * (1 + -1 * Complex.I * env "c" * t)⁻¹) := Complex.slitPlane_ne_zero h1
    have hl2 : (Interp.complex.withExt E).lnDefined _ := Complex.slitPlane_ne_zero h2
    refine ⟨_, fun n => if n = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => ?_,
      (((g3.const_mul (-1)).fun_mul k2).mul_const (env "e")⁻¹).fun_add ((g3.fun_mul k3).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · simp only [String.reduceEq, ite_true, ite_false]
      ring
    · tauto
    · tauto
    · simp only [String.reduceEq, ite_true, ite_false]
      rw [mul_pow, k5]
      field_simp
      ring

theorem rule4_thin (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule4.heads) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) rule4.x rule4.conditions rule4.body rule4.offCutComplex := by
  have K := PowerCalc.complexWith E
  have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    imaginaryUnit_complex (by simp [rule4.heads]) hE
  refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
  simp [rule4, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two] at hcs hF he
  obtain ⟨hcd, hc, -⟩ := hcs
  obtain ⟨⟨hx, hA⟩, -⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := (hx0.and hA).mono fun v h h1 =>
    one_add_sq_ne h.2 (by have := h.1; field_simp; linear_combination h1)
  have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
  have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
    linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
  have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
    linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
  rcases he with rfl | rfl | rfl
  · exact ⟨hx.mono fun v h => by simpa [DefinedF, evalF] using h,
    (varies_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
      simp [evalF, K.pow_neg_one, K.pow_two]⟩
  · exact ⟨h0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, h],
    (Varies.moebius (a := 2) (b := 0) (c := 1) (d := -(Complex.I * env "c")) (by simp [hc])
      (h0.mono fun v h => by simpa only [neg_mul] using h)).congr fun v => by
        simp [evalF, evalArgsF, hi.1, K.pow_neg_one]⟩
  refine ⟨h0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, h, hk],
    (Varies.moebius (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
      (c := env "c" * env "d" + Complex.I * env "e")
      (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
      (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
  · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
        (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
      linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
        Complex.I_sq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
      (mul_ne_zero Complex.I_ne_zero hk') h1
  · simp only [evalF, evalArgsF, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
      not_false_eq_true, Function.update_of_ne, String.reduceEq, Int.cast_ofNat,
      Int.cast_one, Int.cast_neg]
    ring_nf

/-- Off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule4.heads, Heads.imaginaryUnit])
    rule4_thin fun E hE env hc t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule4.heads) (by simp [rule4.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := ht
    obtain ⟨hk, c0, e0⟩ := hc
    have hsq := one_add_sq_ne_of_inv w0 (Complex.slitPlane_ne_zero hcut.1)
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h1 := hcut.2.1
    have h2 := hcut.2.2
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have g3 : HasDerivAt (fun v => env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * v)⁻¹) _ t :=
      (((hasDerivAt_arctan_inv hd w0 hcut.1).2).const_mul (env "b")).const_add (env "a")
    obtain ⟨k0, k1, l₁, l₂, k2, k3, k4⟩ := hasDerivAt_ln_pair h9 hk h1 h2
    have k6 := mul_ne_zero k0 k1
    replace k2 : HasDerivAt (fun v => (Interp.complex.withExt E).ln _) l₁ t := k2
    replace k3 : HasDerivAt (fun v => (Interp.complex.withExt E).ln _) l₂ t := k3
    have k5 : l₂ = l₁ + env "e" * (env "d" + env "e" * t)⁻¹ := by rw [← k4 c0 x0]; ring
    have hl1 : (Interp.complex.withExt E).lnDefined (2 * (1 + -1 * Complex.I * env "c" * t)⁻¹) := Complex.slitPlane_ne_zero h1
    have hl2 : (Interp.complex.withExt E).lnDefined _ := Complex.slitPlane_ne_zero h2
    refine ⟨_, fun n => if n = "I1" then -1 * env "b" * env "c" * (env "e")⁻¹ else env "b" * env "c" * (env "e")⁻¹, _, fun v z => ?_,
      (((g3.const_mul (-1)).fun_mul k2).mul_const (env "e")⁻¹).fun_add ((g3.fun_mul k3).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · simp only [String.reduceEq, ite_true, ite_false]
      ring
    · tauto
    · tauto
    · simp only [String.reduceEq, ite_true, ite_false]
      rw [mul_pow, k5]
      field_simp
      ring

end OSR.Rubi.S5_3_3
