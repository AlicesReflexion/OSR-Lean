module

public import OSR.Rubi.C5.S5_3_4.Proofs33
public import OSR.Toolkit.ArctanLogarithm
public import OSR.Toolkit.ConjugateQuotient
public import OSR.Toolkit.LocallyConstantSum

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: `ln (f + c² f x²) arctan(c x)/x` over ℂ

`ln (f + c² f x²)` and `ln (1 - i c x) + ln (1 + i c x)` differ by a locally constant function off the branch cuts. -/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of `arctan w`, both logarithms are off theirs. -/
theorem one_add_mul_I_mem {w : ℂ} (h : 1 + w ^ 2 ∈ Complex.slitPlane) :
    1 + Complex.I * w ∈ Complex.slitPlane ∧ 1 + -1 * Complex.I * w ∈ Complex.slitPlane := by
  obtain ⟨h1, h2⟩ := slitPlane_arctan_factors h
  exact ⟨h2, by rwa [show 1 + -1 * Complex.I * w = 1 + -(Complex.I * w) by ring]⟩

/-- `ln (f + c² f x²) - ln (1 - i w) - ln (1 + i w)` for `w = c x`. -/
theorem hasDerivAt_ln_split {c f g t : ℂ} (hg : g = c ^ 2 * f) (h0 : f + g * t ^ 2 ∈ Complex.slitPlane)
    (h : 1 + (c * t) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Complex.log (f + g * v ^ 2) + -1 * Complex.log (1 + -1 * Complex.I * c * v) +
      -1 * Complex.log (1 + Complex.I * c * v)) 0 t := by
  obtain ⟨h1, h2⟩ := one_add_mul_I_mem h
  rw [show 1 + -1 * Complex.I * (c * t) = 1 + -1 * Complex.I * c * t by ring] at h2
  rw [show 1 + Complex.I * (c * t) = 1 + Complex.I * c * t by ring] at h1
  have d0 := (((hasDerivAt_pow 2 t).const_mul g).const_add f).clog h0
  have d1 := (((hasDerivAt_id' t).const_mul (Complex.I * c)).const_add 1).clog h1
  have d2 := (((hasDerivAt_id' t).const_mul (-1 * Complex.I * c)).const_add 1).clog h2
  refine ((d0.fun_add (d2.const_mul (-1))).fun_add (d1.const_mul (-1))).congr_deriv ?_
  have n0 := Complex.slitPlane_ne_zero h0
  have n1 := Complex.slitPlane_ne_zero h1
  have n2 := Complex.slitPlane_ne_zero h2
  have n3 := Complex.slitPlane_ne_zero h
  have e : f + g * t ^ 2 = f * ((1 + Complex.I * c * t) * (1 + -1 * Complex.I * c * t)) := by
    rw [hg]
    linear_combination (c ^ 2 * t ^ 2 * f) * Complex.I_sq
  have f0 : f ≠ 0 := left_ne_zero_of_mul (e ▸ n0)
  rw [e, hg]
  push_cast
  generalize hu : 1 + Complex.I * c * t = u at *
  generalize hv : 1 + -1 * Complex.I * c * t = v at *
  field_simp
  linear_combination (Complex.I * c) * hv - (Complex.I * c) * hu + (2 * c ^ 2 * t) * Complex.I_sq

/-- `ln (f + c² f x²) - ln (c² x²) - ln (1 - i/w) - ln (1 + i/w)` for `w = c x`. -/
theorem hasDerivAt_ln_split_inv {c f g t : ℂ} (hg : g = c ^ 2 * f) (h0 : f + g * t ^ 2 ∈ Complex.slitPlane)
    (h' : c ^ 2 * t ^ 2 ∈ Complex.slitPlane) (h : 1 + (c * t)⁻¹ ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Complex.log (f + g * v ^ 2) + -1 * Complex.log (c ^ 2 * v ^ 2) +
      -1 * Complex.log (1 + -1 * Complex.I * (c * v)⁻¹) + -1 * Complex.log (1 + Complex.I * (c * v)⁻¹)) 0 t := by
  obtain ⟨h1, h2⟩ := one_add_mul_I_mem h
  have q := Complex.slitPlane_ne_zero h'
  have c0 : c ≠ 0 := fun h => q (by simp [h])
  have t0 : t ≠ 0 := fun h => q (by simp [h])
  have hw := (hasDerivAt_mul_const_left c t).fun_inv (mul_ne_zero c0 t0)
  have d0 := (((hasDerivAt_pow 2 t).const_mul g).const_add f).clog h0
  have d3 := ((hasDerivAt_pow 2 t).const_mul (c ^ 2)).clog h'
  have d1 := ((hw.const_mul Complex.I).const_add 1).clog h1
  have d2 := ((hw.const_mul (-1 * Complex.I)).const_add 1).clog h2
  refine (((d0.fun_add (d3.const_mul (-1))).fun_add (d2.const_mul (-1))).fun_add (d1.const_mul (-1))).congr_deriv ?_
  have n0 := Complex.slitPlane_ne_zero h0
  have n1 := Complex.slitPlane_ne_zero h1
  have n2 := Complex.slitPlane_ne_zero h2
  have e : f + g * t ^ 2 = f * (c * t) ^ 2 * ((1 + Complex.I * (c * t)⁻¹) * (1 + -1 * Complex.I * (c * t)⁻¹)) := by
    rw [hg]
    field_simp
    linear_combination f * Complex.I_sq
  have f0 : f ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (e ▸ n0))
  rw [e, hg]
  push_cast
  have hu : (1 + Complex.I * (c * t)⁻¹) * (c * t) = c * t + Complex.I := by field_simp
  have hv : (1 + -1 * Complex.I * (c * t)⁻¹) * (c * t) = c * t - Complex.I := by field_simp; ring
  generalize 1 + Complex.I * (c * t)⁻¹ = u at *
  generalize 1 + -1 * Complex.I * (c * t)⁻¹ = v at *
  have hu' : u = (c * t + Complex.I) * (c * t)⁻¹ := by rw [← hu]; field_simp
  have hv' : v = (c * t - Complex.I) * (c * t)⁻¹ := by rw [← hv]; field_simp
  have m1 : c * t + Complex.I ≠ 0 := hu ▸ mul_ne_zero n1 (mul_ne_zero c0 t0)
  have m2 : c * t - Complex.I ≠ 0 := hv ▸ mul_ne_zero n2 (mul_ne_zero c0 t0)
  rw [hu', hv']
  field_simp
  ring

/-- `g ≠ 0` or `f > 0`, where `ln (f + g x²)` has a value. -/
theorem split_ne {E : Ext ℂ} {c f g t : ℂ} (hg : g = c ^ 2 * f) (h : f + g * t ^ 2 ≠ 0)
    (hc : c ≠ 0 ∨ (Interp.complex.withExt E).lt 0 f) : g ≠ 0 ∨ (Interp.complex.withExt E).lt 0 f :=
  hc.imp_left fun c0 => by
    rw [hg]
    exact mul_ne_zero (pow_ne_zero 2 c0) fun f0 => h (by rw [hg, f0]; ring)

/-- Off the branch cuts of the logarithm and the arctangent. -/
theorem rule148_v2fractional_complex : CRule.HoldsFX rule148.heads rule148 .complex := by
  refine holdsFX_offCut_sum (by decide) (by simp [Supported, rule148.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_cons (fun env _ => cutThin_arctan _ env (by simp)) fun env hc t hF =>
      thin_quadratic (by decide) ?_ hF) fun E hE env hc t ht hcut => ?_
  · have hc := (Laws.complexWith E).conds hc
    have ht := ((Laws.complexWith E).read _ _).2.1 ((definedF_cutAway_complex _ _).1 hF.self_of_nhds).1
    simp only [rule148] at hc ht
    read_rule at hc ht
    exact split_ne hc.1 (t := t) (by tauto) hc.2
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule148.heads) (by simp [rule148.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule148, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht hcut ⊢
    read_rule at hc ht hcut ⊢
    simp only [hi]
    obtain ⟨h1, h2⟩ := hcut
    obtain ⟨hg, -⟩ := hc
    obtain ⟨m1, m2⟩ := one_add_mul_I_mem h2
    have hA : (Interp.complex.withExt E).arctanDefined (env "c" * t) := by tauto
    obtain ⟨g1, g2, e⟩ := arctan_split hA m2
    have a1 : 1 + -1 * Complex.I * env "c" * t = 1 + -1 * Complex.I * (env "c" * t) := by ring
    have a2 : 1 + Complex.I * env "c" * t = 1 + Complex.I * (env "c" * t) := by ring
    refine ⟨fun n => if n = "I1" then fun v => (Interp.complex.withExt E).ln (env "f" + env "g" * v ^ 2) +
          -1 * (Interp.complex.withExt E).ln (1 + -1 * Complex.I * env "c" * v) +
            -1 * (Interp.complex.withExt E).ln (1 + Complex.I * env "c" * v)
        else if n = "I2" then fun _ => Complex.I * 2⁻¹ else fun _ => -1 * Complex.I * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
    · simp
      ring
    · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact hasDerivAt_ln_split hg h1 h2, by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (Complex.I * (2 : ℂ)⁻¹), by rw [a1]; tauto⟩,
        by simpa using hasDerivAt_const t (-(Complex.I * (2 : ℂ)⁻¹)), by rw [a2]; tauto⟩
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, String.reduceEq, or_false, ite_false]
      rw [a1, a2]
      have two : ¬(2 : ℂ) = 0 := two_ne_zero
      tauto
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
      read_rule
      simp only [hi, a1, a2, e]
      ring

/-- Off the branch cuts of the two logarithms and the arctangent. -/
theorem rule149_v2fractional_complex : CRule.HoldsFX rule149.heads rule149 .complex := by
  refine holdsFX_offCut_sum (by decide) (by simp [Supported, rule149.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_cons (cutThin_cons (fun env _ => cutThin_arccot (by decide) env (by simp)) ?_) fun env hc t hF =>
      thin_quadratic (by decide) ?_ hF) fun E hE env hc t ht hcut => ?_
  · refine cutThin_of_deriv fun env _ t ht => ?_
    have ht := ((Laws.complexWith E).read _ _).2.1 ((definedF_cutAway_complex _ _).1 (((Laws.complexWith E).read _ _).2.2 ht)).1
    simp only [rule149] at ht ⊢
    read_rule at ht ⊢
    have q0 : env "c" * t ≠ 0 := by tauto
    refine ⟨env "c" ^ 2 * (2 * t), ((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).congr_deriv (by push_cast; ring), ?_⟩
    simpa [and_comm] using q0
  · have hc := (Laws.complexWith E).conds hc
    have ht := ((Laws.complexWith E).read _ _).2.1 ((definedF_cutAway_complex _ _).1 hF.self_of_nhds).1
    simp only [rule149] at hc ht
    read_rule at hc ht
    exact split_ne hc (t := t) (by tauto) (.inl (left_ne_zero_of_mul (b := t) (by tauto)))
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule149.heads) (by simp [rule149.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule149, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht hcut ⊢
    read_rule at hc ht hcut ⊢
    simp only [hi]
    obtain ⟨h1, h3, h2⟩ := hcut
    obtain ⟨m1, m2⟩ := one_add_mul_I_mem h2
    have hA : (Interp.complex.withExt E).arctanDefined (env "c" * t)⁻¹ := by tauto
    have h4 : (Interp.complex.withExt E).lnDefined (env "c" ^ 2 * t ^ 2) := Complex.slitPlane_ne_zero h3
    obtain ⟨g1, g2, e⟩ := arctan_split hA m2
    refine ⟨fun n => if n = "I1" then fun v => (Interp.complex.withExt E).ln (env "f" + env "g" * v ^ 2) +
          -1 * (Interp.complex.withExt E).ln (env "c" ^ 2 * v ^ 2) +
            -1 * (Interp.complex.withExt E).ln (1 + -1 * Complex.I * (env "c" * v)⁻¹) +
              -1 * (Interp.complex.withExt E).ln (1 + Complex.I * (env "c" * v)⁻¹)
        else if n = "I2" then fun _ => 1
        else if n = "I3" then fun _ => Complex.I * 2⁻¹ else fun _ => -1 * Complex.I * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
    · simp
      ring
    · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact hasDerivAt_ln_split_inv hc h1 h3 h2, by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (1 : ℂ), by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (Complex.I * (2 : ℂ)⁻¹), by tauto⟩,
        by simpa using hasDerivAt_const t (-(Complex.I * (2 : ℂ)⁻¹)), by tauto⟩
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, String.reduceEq, or_false, ite_false]
      have two : ¬(2 : ℂ) = 0 := two_ne_zero
      tauto
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
      read_rule
      simp only [hi, e]
      ring

end OSR.Rubi.S5_3_4
