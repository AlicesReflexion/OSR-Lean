module

public import OSR.Rubi.C5.S5_5_1.Stated2
public import OSR.Toolkit.ArctanPowers
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.CutResultSeveral
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.VariesQuadratic
public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: `(a + b arcsec (c x))/(d + e x)` and the arccosecant, over ℂ

With `z = 1/(c x)`, `θ = arccos z`, and `w = e^(i θ)`: `1 + w² = 2 z w`, so that for `R² = e² - c² d²` the product
`(1 + (e - R) w/(c d)) (1 + (e + R) w/(c d))` is `2 w (e + c d z)/(c d)`.  For the arccosecant `w = -i e^(i θ)`. -/

namespace OSR.Rubi.S5_5_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The derivative of the three logarithms. -/
theorem hasDerivAt_three_logs {w : ℂ → ℂ} {w' t c d e R z : ℂ} (hw : HasDerivAt w w' t)
    (h1 : 1 + (e + -1 * R) * w t * (c * d)⁻¹ ∈ Complex.slitPlane) (h2 : 1 + (e + R) * w t * (c * d)⁻¹ ∈ Complex.slitPlane)
    (h3 : 1 + w t ^ 2 ∈ Complex.slitPlane) (hz : 1 + w t ^ 2 = 2 * z * w t) (hR : R ^ 2 = -1 * c ^ 2 * d ^ 2 + e ^ 2)
    (hcd : c * d ≠ 0) :
    HasDerivAt (fun v => Complex.log (1 + (e + -1 * R) * w v * (c * d)⁻¹) + Complex.log (1 + (e + R) * w v * (c * d)⁻¹) +
      -1 * Complex.log (1 + w v ^ 2)) (w' * (w t)⁻¹ * (e * (z - w t) * (z * (e + c * d * z))⁻¹)) t := by
  have n1 := Complex.slitPlane_ne_zero h1
  have n2 := Complex.slitPlane_ne_zero h2
  have n3 := Complex.slitPlane_ne_zero h3
  have n4 : 2 * z * w t ≠ 0 := hz ▸ n3
  have w0 : w t ≠ 0 := right_ne_zero_of_mul n4
  have z0 : z ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul n4)
  have hp : (1 + (e + -1 * R) * w t * (c * d)⁻¹) * (1 + (e + R) * w t * (c * d)⁻¹) = 2 * w t * (e + c * d * z) * (c * d)⁻¹ := by
    have c0 := left_ne_zero_of_mul hcd
    have d0 := right_ne_zero_of_mul hcd
    field_simp
    linear_combination -w t ^ 2 * hR + c ^ 2 * d ^ 2 * hz
  have z1 : e + c * d * z ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (hp ▸ mul_ne_zero n1 n2))
  have g1 := (((hw.const_mul (e + -1 * R)).mul_const (c * d)⁻¹).const_add 1).clog h1
  have g2 := (((hw.const_mul (e + R)).mul_const (c * d)⁻¹).const_add 1).clog h2
  have g3 := ((hw.fun_pow 2).const_add 1).clog h3
  refine ((g1.fun_add g2).fun_add (g3.const_mul (-1))).congr_deriv ?_
  have e1 : (e + -1 * R) * w' * (c * d)⁻¹ / (1 + (e + -1 * R) * w t * (c * d)⁻¹) + (e + R) * w' * (c * d)⁻¹ / (1 + (e + R) * w t * (c * d)⁻¹) =
      w' * (e + c * d * w t) * (w t * (e + c * d * z))⁻¹ := by
    rw [div_add_div _ _ n1 n2, hp]
    have c0 := left_ne_zero_of_mul hcd
    have d0 := right_ne_zero_of_mul hcd
    field_simp
    linear_combination -2 * w' * w t * hR
  rw [e1, hz]
  field_simp
  push_cast
  ring

section
variable {E : Ext ℂ} {c v : ℂ}

local notation "J" => Interp.complex.withExt E

/-- The derivatives of `arccos (1/(c x))` and `arcsin (1/(c x))`. -/
theorem hasDerivAt_arc_inv (h0 : c * v ≠ 0) (h : (J).fnDefined .arcsin (c * v)⁻¹) :
    (J).rootDefined (1 - (c * v)⁻¹ ^ 2) 2 ∧ (J).root (1 - (c * v)⁻¹ ^ 2) 2 ≠ 0 ∧ (J).root (1 - (c * v)⁻¹ ^ 2) 2 ^ 2 = 1 - (c * v)⁻¹ ^ 2 ∧
    HasDerivAt (fun v => (J).fn .arccos (c * v)⁻¹) ((c * v ^ 2 * (J).root (1 - (c * v)⁻¹ ^ 2) 2)⁻¹) v ∧
    HasDerivAt (fun v => (J).fn .arcsin (c * v)⁻¹) (-(c * v ^ 2 * (J).root (1 - (c * v)⁻¹ ^ 2) 2)⁻¹) v := by
  have ic := InvCalc.complexWith E
  have L := Laws.complexWith E
  have z0 : 1 - (c * v)⁻¹ ^ 2 ≠ 0 := Complex.slitPlane_ne_zero h
  have hr := ic.arcsin_root _ h
  have r0 := ic.root_ne hr z0
  have hl : HasDerivAt (fun v => c * v) c v := by simpa using (hasDerivAt_id' v).const_mul c
  have hu := hl.fun_inv h0
  have c0 := left_ne_zero_of_mul h0
  have v0 := right_ne_zero_of_mul h0
  refine ⟨hr, r0, L.root_sq _ hr, ((ic.arccos _ h z0).comp v hu).congr_deriv ?_, ((ic.arcsin _ h z0).comp v hu).congr_deriv ?_⟩ <;>
  · generalize (J).root (1 - (c * v)⁻¹ ^ 2) 2 = s at *
    field_simp

theorem exp_arccos_eq {z : ℂ} (h : (J).fnDefined .arccos z) :
    Complex.exp (Complex.I * (J).fn .arccos z) = z + Complex.I * (J).root (1 - z ^ 2) 2 := by
  have V := InvValues.complexWith E
  have h1 : Complex.cos ((J).fn .arccos z) = z := V.cos_arccos _ h
  have h2 : Complex.sin ((J).fn .arccos z) = _ := V.sin_arccos _ h
  rw [mul_comm, Complex.exp_mul_I, h1, h2, mul_comm]

theorem exp_arcsin_eq {z : ℂ} (h : (J).fnDefined .arcsin z) :
    Complex.exp (Complex.I * (J).fn .arcsin z) = (J).root (1 - z ^ 2) 2 + Complex.I * z := by
  have V := InvValues.complexWith E
  have h1 : Complex.cos ((J).fn .arcsin z) = _ := V.cos_arcsin _ h
  have h2 : Complex.sin ((J).fn .arcsin z) = z := V.sin_arcsin _ h
  rw [mul_comm, Complex.exp_mul_I, h1, h2, mul_comm]

/-- `w` and its derivative. -/
theorem hasDerivAt_w_arccos (h0 : c * v ≠ 0) (h : (J).fnDefined .arccos (c * v)⁻¹) :
    HasDerivAt (fun v => Complex.exp (Complex.I * (J).fn .arccos (c * v)⁻¹)) (Complex.I * ((c * v ^ 2 * (J).root (1 - (c * v)⁻¹ ^ 2) 2)⁻¹) * (Complex.exp (Complex.I * (J).fn .arccos (c * v)⁻¹))) v ∧
      1 + (Complex.exp (Complex.I * (J).fn .arccos (c * v)⁻¹)) ^ 2 = 2 * (c * v)⁻¹ * (Complex.exp (Complex.I * (J).fn .arccos (c * v)⁻¹)) ∧
      (c * v)⁻¹ - (Complex.exp (Complex.I * (J).fn .arccos (c * v)⁻¹)) = -Complex.I * (J).root (1 - (c * v)⁻¹ ^ 2) 2 := by
  obtain ⟨-, -, h3, h4, h5⟩ := hasDerivAt_arc_inv h0 (((InvCalc.complexWith E).arccos_iff _).1 h)
  refine ⟨((h4.const_mul Complex.I).cexp).congr_deriv (by ring), ?_, ?_⟩
  · rw [exp_arccos_eq h]
    linear_combination Complex.I ^ 2 * h3 + (1 - (c * v)⁻¹ ^ 2) * Complex.I_sq
  · rw [exp_arccos_eq h]
    ring

theorem varies_w_arccos {t : ℂ} (h : ∀ᶠ v in 𝓝 t, c * v ≠ 0 ∧ (J).fnDefined .arccos (c * v)⁻¹) :
    Varies t fun v => Complex.exp (Complex.I * (J).fn .arccos (c * v)⁻¹) := by
  refine ⟨_, (h.filter_mono nhdsWithin_le_nhds).mono fun v hv => ⟨(hasDerivAt_w_arccos hv.1 hv.2).1, ?_⟩⟩
  obtain ⟨-, r0, -⟩ := hasDerivAt_arc_inv hv.1 (((InvCalc.complexWith E).arccos_iff _).1 hv.2)
  have k : (c * v ^ 2 * (J).root (1 - (c * v)⁻¹ ^ 2) 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hv.1) (pow_ne_zero 2 (right_ne_zero_of_mul hv.1))) r0
  simp [Complex.exp_ne_zero, Complex.I_ne_zero] at k ⊢
  tauto

/-- `w` and its derivative. -/
theorem hasDerivAt_w_arcsin (h0 : c * v ≠ 0) (h : (J).fnDefined .arcsin (c * v)⁻¹) :
    HasDerivAt (fun v => -1 * Complex.I * Complex.exp (Complex.I * (J).fn .arcsin (c * v)⁻¹)) (Complex.I * (-(c * v ^ 2 * (J).root (1 - (c * v)⁻¹ ^ 2) 2)⁻¹) * (-1 * Complex.I * Complex.exp (Complex.I * (J).fn .arcsin (c * v)⁻¹))) v ∧
      1 + (-1 * Complex.I * Complex.exp (Complex.I * (J).fn .arcsin (c * v)⁻¹)) ^ 2 = 2 * (c * v)⁻¹ * (-1 * Complex.I * Complex.exp (Complex.I * (J).fn .arcsin (c * v)⁻¹)) ∧
      (c * v)⁻¹ - (-1 * Complex.I * Complex.exp (Complex.I * (J).fn .arcsin (c * v)⁻¹)) = Complex.I * (J).root (1 - (c * v)⁻¹ ^ 2) 2 := by
  obtain ⟨-, -, h3, h4, h5⟩ := hasDerivAt_arc_inv h0 (h)
  refine ⟨(((h5.const_mul Complex.I).cexp).const_mul (-1 * Complex.I)).congr_deriv (by ring), ?_, ?_⟩
  · rw [exp_arcsin_eq h]
    linear_combination Complex.I ^ 2 * h3 + (1 + Complex.I ^ 2 * (c * v)⁻¹ ^ 2 + 2 * Complex.I * (J).root (1 - (c * v)⁻¹ ^ 2) 2 * (c * v)⁻¹) * Complex.I_sq
  · rw [exp_arcsin_eq h]
    linear_combination (c * v)⁻¹ * Complex.I_sq

theorem varies_w_arcsin {t : ℂ} (h : ∀ᶠ v in 𝓝 t, c * v ≠ 0 ∧ (J).fnDefined .arcsin (c * v)⁻¹) :
    Varies t fun v => -1 * Complex.I * Complex.exp (Complex.I * (J).fn .arcsin (c * v)⁻¹) := by
  refine ⟨_, (h.filter_mono nhdsWithin_le_nhds).mono fun v hv => ⟨(hasDerivAt_w_arcsin hv.1 hv.2).1, ?_⟩⟩
  obtain ⟨-, r0, -⟩ := hasDerivAt_arc_inv hv.1 (hv.2)
  have k : (c * v ^ 2 * (J).root (1 - (c * v)⁻¹ ^ 2) 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hv.1) (pow_ne_zero 2 (right_ne_zero_of_mul hv.1))) r0
  simp [Complex.exp_ne_zero, Complex.I_ne_zero] at k ⊢
  tauto

end

/-- Off the cuts of the three logarithms. -/
theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex := by
  refine holdsFX_offCut_values (by simp [rule11]) (by simp [Supported, rule11.heads, Heads.imaginaryUnit])
    (fun E hE => cutThin_of_varies fun env hc t ht e he => ?_) fun E hE env hc t ht hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule11.heads) (by simp [rule11.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have L := Laws.complexWith E
    replace hc := L.conds hc
    have ht' : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ (Interp.complex.withExt E).fnDefined .arccos (env "c" * v)⁻¹ :=
      ht.mono fun v hv => by
        replace hv := (L.read _ _).2.1 hv
        simp only [rule11] at hv
        read_rule at hv
        tauto
    simp only [rule11] at hc
    read_rule at hc
    obtain ⟨d0, e0, -, hR⟩ := hc
    simp only [(PowerCalc.complexWith E).pow_two] at hR
    have c0 : env "c" ≠ 0 := left_ne_zero_of_mul ht'.self_of_nhds.1
    have hs := L.root_sq _ hR
    have hcd := mul_ne_zero c0 d0
    have hk : (env "e" + -1 * (Interp.complex.withExt E).root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "e" + (Interp.complex.withExt E).root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) ≠ 0 := fun h =>
      mul_ne_zero hcd hcd (by linear_combination h + hs)
    have hw := varies_w_arccos ht'
    have hd : ∀ v, env "c" * v ≠ 0 ∧ (Interp.complex.withExt E).fnDefined .arccos (env "c" * v)⁻¹ → 
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e := fun v hv => by
        refine (L.read _ _).2.2 ?_
        simp only [rule11, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> read_rule <;> tauto
    refine ⟨ht'.mono hd, ?_⟩
    simp only [rule11, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · refine ((hw.const_mul (mul_ne_zero (left_ne_zero_of_mul hk) (inv_ne_zero hcd))).const_add 1).congr fun v => ?_
      rw [(L.read _ _).1, show rule11.x = "x" from rfl]
      read_rule
      rw [hi]
      change 1 + _ * Complex.exp _ * _ = _
      ring
    · refine ((hw.const_mul (mul_ne_zero (right_ne_zero_of_mul hk) (inv_ne_zero hcd))).const_add 1).congr fun v => ?_
      rw [(L.read _ _).1, show rule11.x = "x" from rfl]
      read_rule
      rw [hi]
      change 1 + _ * Complex.exp _ * _ = _
      ring
    · refine (varies_one_add_sq hw (ht'.mono fun v hv => (hasDerivAt_w_arccos hv.1 hv.2).1.differentiableAt)).congr fun v => ?_
      rw [(L.read _ _).1, show rule11.x = "x" from rfl]
      read_rule
      rw [hi]
      change 1 + Complex.exp _ = _
      rw [mul_assoc, two_mul, Complex.exp_add]
      ring
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule11.heads) (by simp [rule11.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have hl : (Interp.complex.withExt E).ln = Complex.log := rfl
  have he : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have hln : ∀ u : ℂ, (Interp.complex.withExt E).lnDefined u ↔ u ≠ 0 := fun u => Iff.rfl
  have L := Laws.complexWith E
  simp only [rule11, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
  read_rule at hc ht hcut
  simp only [hi, he] at hcut
  obtain ⟨d0, e0, -, hR⟩ := hc
  simp only [(PowerCalc.complexWith E).pow_two] at hR
  have hx : env "c" * t ≠ 0 := ht.1.1
  have hf : (Interp.complex.withExt E).fnDefined .arccos (env "c" * t)⁻¹ := ht.1.2
  have hy : env "d" + env "e" * t ≠ 0 := ht.2
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul hx
  have hcd := mul_ne_zero c0 d0
  obtain ⟨s1, s2, s3, a1, a2⟩ := hasDerivAt_arc_inv hx (((InvCalc.complexWith E).arccos_iff _).1 hf)
  obtain ⟨w1, w2, w3⟩ := hasDerivAt_w_arccos hx hf
  have e2 : ∀ v : ℂ, 1 + Complex.exp (2 * Complex.I * (Interp.complex.withExt E).fn .arccos (env "c" * v)⁻¹) =
      1 + (Complex.exp (Complex.I * (Interp.complex.withExt E).fn .arccos (env "c" * v)⁻¹)) ^ 2 := fun v => by
    rw [mul_assoc, two_mul, Complex.exp_add]
    ring
  have eS : 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ = 1 - (env "c" * t)⁻¹ ^ 2 := by rw [inv_pow, mul_pow]; ring
  simp only [e2] at hcut
  obtain ⟨c1, c2, c3⟩ := hcut
  have hΛ := hasDerivAt_three_logs w1 c1 c2 c3 w2 (L.root_sq _ hR) hcd
  have n1 := Complex.slitPlane_ne_zero c1
  have n2 := Complex.slitPlane_ne_zero c2
  have n3 := Complex.slitPlane_ne_zero c3
  have hθ := (a1.const_mul (env "b")).const_add (env "a")
  refine ⟨_, fun n => if n = "I3" then env "b" * (env "c" * env "e")⁻¹ else -1 * env "b" * (env "c" * env "e")⁻¹, _, fun v z => ?_, (hθ.fun_mul hΛ).mul_const (env "e")⁻¹, ?_, fun z => ?_, ?_⟩
  · simp only [rule11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    simp only [hi, hl, he, e2]
    ring
  · simp only [rule11, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    simp only [hi, hln, he, e2, eS]
    have k := mul_ne_zero (pow_ne_zero 2 t0) s2
    have k' : env "c" ^ 2 * t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
    tauto
  · simp only [rule11, List.map_cons, List.map_nil]
    read_rule
    simp only [hi, hln, he, e2]
    have k := mul_ne_zero c0 e0
    tauto
  · simp only [rule11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    simp only [hi, hl, he, e2, eS]
    rw [w3]
    have w0 : Complex.exp (Complex.I * (Interp.complex.withExt E).fn .arccos (env "c" * t)⁻¹) ≠ 0 := by simp [Complex.exp_ne_zero]
    generalize Complex.exp (Complex.I * (Interp.complex.withExt E).fn .arccos (env "c" * t)⁻¹) = W at *
    generalize Complex.log _ = l1
    generalize Complex.log _ = l2
    generalize Complex.log _ = l3
    generalize (Interp.complex.withExt E).root (1 - (env "c" * t)⁻¹ ^ 2) 2 = s at *
    generalize (Interp.complex.withExt E).fn .arccos (env "c" * t)⁻¹ = θ at *
    have k : env "e" + env "c" * env "d" * (env "c" * t)⁻¹ = (env "d" + env "e" * t) * t⁻¹ := by
      field_simp
      ring
    rw [k]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Off the cuts of the three logarithms. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex := by
  refine holdsFX_offCut_values (by simp [rule12]) (by simp [Supported, rule12.heads, Heads.imaginaryUnit])
    (fun E hE => cutThin_of_varies fun env hc t ht e he => ?_) fun E hE env hc t ht hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule12.heads) (by simp [rule12.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have L := Laws.complexWith E
    replace hc := L.conds hc
    have ht' : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ (Interp.complex.withExt E).fnDefined .arcsin (env "c" * v)⁻¹ :=
      ht.mono fun v hv => by
        replace hv := (L.read _ _).2.1 hv
        simp only [rule12] at hv
        read_rule at hv
        tauto
    simp only [rule12] at hc
    read_rule at hc
    obtain ⟨d0, e0, -, hR⟩ := hc
    simp only [(PowerCalc.complexWith E).pow_two] at hR
    have c0 : env "c" ≠ 0 := left_ne_zero_of_mul ht'.self_of_nhds.1
    have hs := L.root_sq _ hR
    have hcd := mul_ne_zero c0 d0
    have hk : (env "e" + -1 * (Interp.complex.withExt E).root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "e" + (Interp.complex.withExt E).root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) ≠ 0 := fun h =>
      mul_ne_zero hcd hcd (by linear_combination h + hs)
    have hw := varies_w_arcsin ht'
    have hd : ∀ v, env "c" * v ≠ 0 ∧ (Interp.complex.withExt E).fnDefined .arcsin (env "c" * v)⁻¹ → 
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e := fun v hv => by
        refine (L.read _ _).2.2 ?_
        simp only [rule12, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> read_rule <;> tauto
    refine ⟨ht'.mono hd, ?_⟩
    simp only [rule12, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · refine ((hw.const_mul (mul_ne_zero (left_ne_zero_of_mul hk) (inv_ne_zero hcd))).const_add 1).congr fun v => ?_
      rw [(L.read _ _).1, show rule12.x = "x" from rfl]
      read_rule
      rw [hi]
      change 1 + _ * Complex.exp _ * _ = _
      ring
    · refine ((hw.const_mul (mul_ne_zero (right_ne_zero_of_mul hk) (inv_ne_zero hcd))).const_add 1).congr fun v => ?_
      rw [(L.read _ _).1, show rule12.x = "x" from rfl]
      read_rule
      rw [hi]
      change 1 + _ * Complex.exp _ * _ = _
      ring
    · refine (varies_one_add_sq hw (ht'.mono fun v hv => (hasDerivAt_w_arcsin hv.1 hv.2).1.differentiableAt)).congr fun v => ?_
      rw [(L.read _ _).1, show rule12.x = "x" from rfl]
      read_rule
      rw [hi]
      change 1 + -1 * Complex.exp _ = _
      rw [mul_assoc, two_mul, Complex.exp_add]
      linear_combination -Complex.exp (Complex.I * (Interp.complex.withExt E).fn .arcsin (env "c" * v)⁻¹) ^ 2 * Complex.I_sq
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule12.heads) (by simp [rule12.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have hl : (Interp.complex.withExt E).ln = Complex.log := rfl
  have he : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have hln : ∀ u : ℂ, (Interp.complex.withExt E).lnDefined u ↔ u ≠ 0 := fun u => Iff.rfl
  have L := Laws.complexWith E
  simp only [rule12, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
  read_rule at hc ht hcut
  simp only [hi, he] at hcut
  obtain ⟨d0, e0, -, hR⟩ := hc
  simp only [(PowerCalc.complexWith E).pow_two] at hR
  have hx : env "c" * t ≠ 0 := ht.1.1
  have hf : (Interp.complex.withExt E).fnDefined .arcsin (env "c" * t)⁻¹ := ht.1.2
  have hy : env "d" + env "e" * t ≠ 0 := ht.2
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul hx
  have hcd := mul_ne_zero c0 d0
  obtain ⟨s1, s2, s3, a1, a2⟩ := hasDerivAt_arc_inv hx (hf)
  obtain ⟨w1, w2, w3⟩ := hasDerivAt_w_arcsin hx hf
  have e2 : ∀ v : ℂ, 1 + -1 * Complex.exp (2 * Complex.I * (Interp.complex.withExt E).fn .arcsin (env "c" * v)⁻¹) =
      1 + (-1 * Complex.I * Complex.exp (Complex.I * (Interp.complex.withExt E).fn .arcsin (env "c" * v)⁻¹)) ^ 2 := fun v => by
    rw [mul_assoc, two_mul, Complex.exp_add]
    linear_combination -Complex.exp (Complex.I * (Interp.complex.withExt E).fn .arcsin (env "c" * v)⁻¹) ^ 2 * Complex.I_sq
  have eS : 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ = 1 - (env "c" * t)⁻¹ ^ 2 := by rw [inv_pow, mul_pow]; ring
  simp only [e2] at hcut
  obtain ⟨c1, c2, c3⟩ := hcut
  have e3 : ∀ k W : ℂ, -1 * Complex.I * k * W * (env "c" * env "d")⁻¹ = k * (-1 * Complex.I * W) * (env "c" * env "d")⁻¹ := fun k W => by ring
  simp only [e3] at c1 c2
  have hΛ := hasDerivAt_three_logs w1 c1 c2 c3 w2 (L.root_sq _ hR) hcd
  have n1 := Complex.slitPlane_ne_zero c1
  have n2 := Complex.slitPlane_ne_zero c2
  have n3 := Complex.slitPlane_ne_zero c3
  have hθ := (a2.const_mul (env "b")).const_add (env "a")
  refine ⟨_, fun n => if n = "I3" then -1 * env "b" * (env "c" * env "e")⁻¹ else env "b" * (env "c" * env "e")⁻¹, _, fun v z => ?_, (hθ.fun_mul hΛ).mul_const (env "e")⁻¹, ?_, fun z => ?_, ?_⟩
  · simp only [rule12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    simp only [hi, hl, he, e2, e3]
    ring
  · simp only [rule12, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    simp only [hi, hln, he, e2, e3, eS]
    have k := mul_ne_zero (pow_ne_zero 2 t0) s2
    have k' : env "c" ^ 2 * t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
    tauto
  · simp only [rule12, List.map_cons, List.map_nil]
    read_rule
    simp only [hi, hln, he, e2, e3]
    have k := mul_ne_zero c0 e0
    tauto
  · simp only [rule12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    simp only [hi, hl, he, e2, e3, eS]
    rw [w3]
    have w0 : -1 * Complex.I * Complex.exp (Complex.I * (Interp.complex.withExt E).fn .arcsin (env "c" * t)⁻¹) ≠ 0 := by simp [Complex.exp_ne_zero, Complex.I_ne_zero]
    generalize -1 * Complex.I * Complex.exp (Complex.I * (Interp.complex.withExt E).fn .arcsin (env "c" * t)⁻¹) = W at *
    generalize Complex.log _ = l1
    generalize Complex.log _ = l2
    generalize Complex.log _ = l3
    generalize (Interp.complex.withExt E).root (1 - (env "c" * t)⁻¹ ^ 2) 2 = s at *
    generalize (Interp.complex.withExt E).fn .arcsin (env "c" * t)⁻¹ = θ at *
    have k : env "e" + env "c" * env "d" * (env "c" * t)⁻¹ = (env "d" + env "e" * t) * t⁻¹ := by
      field_simp
      ring
    rw [k]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

end OSR.Rubi.S5_5_1
