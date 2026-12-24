module

public import OSR.Toolkit.ArctanByParts
public import OSR.Toolkit.ArctanLogarithm

@[expose] public section

/-!
# The arctangent of `c x^n` and of `1/(c x^n)`

The derivatives of the powers of `a + b arctan w` for these two arguments `w`, the branch cuts of the arctangent, and the cut
`1 - i w` of the formula `arctan w = (i/2) ln (1 - i w) - (i/2) ln (1 + i w)`.  For `n = 0` the argument is constant.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The derivative of `(a + b arctan w)^p`. -/
theorem Laws.hasDerivAt_arctan_power (L : Laws I P) (A : ArctanCalc I) {w : 𝕜 → 𝕜} {w' a b p t : 𝕜} (hw : HasDerivAt w w' t)
    (hA : I.arctanDefined (w t)) (hP : P.powDefined (a + b * I.arctan (w t)) p) :
    P.powDefined (a + b * I.arctan (w t)) (p + -1) ∧ 1 + w t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => P.pow (a + b * I.arctan (w v)) p)
      (p * P.pow (a + b * I.arctan (w t)) (p + -1) * (b * ((1 + w t ^ 2)⁻¹ * w'))) t := by
  refine ⟨by simpa using L.pow.shift_defined _ _ (-1) hP, A.ne _ hA, L.deriv_pow ?_ (.inr hP)⟩
  exact (((A.arctan _ hA).comp t hw).const_mul b).const_add a

/-- The derivative of `c x^n`, and the value of `x^(2 n)`. -/
theorem Laws.monomial (L : Laws I P) (c : 𝕜) {n t : 𝕜} (h : P.powDefined t n) :
    P.powDefined t (2 * n) ∧ P.pow t (2 * n) = P.pow t n ^ 2 ∧ t ≠ 0 ∧
      HasDerivAt (fun v => c * P.pow v n) (c * (n * (P.pow t n * t⁻¹))) t := by
  have h1 := L.alg.mul_int t n 2 h
  have h0 := L.pow.ne_zero _ _ h
  have h2 : P.pow t (n + -1) = P.pow t n * t⁻¹ := by simpa using L.pow.pow_add_int t n (-1) h0
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h1
  refine ⟨h1.1, h1.2.trans (by norm_cast), h0, ((L.deriv_pow (hasDerivAt_id' t) (.inr h)).const_mul c).congr_deriv ?_⟩
  rw [h2]
  ring

/-- The derivative of `(a + b arctan (c x^n))^p`. -/
theorem Laws.arctan_monomial (L : Laws I P) (A : ArctanCalc I) {a b c n p t : 𝕜} (h : P.powDefined t n)
    (hA : I.arctanDefined (c * P.pow t n)) (hP : P.powDefined (a + b * I.arctan (c * P.pow t n)) p) :
    P.powDefined (a + b * I.arctan (c * P.pow t n)) (p + -1) ∧ 1 + c ^ 2 * P.pow t (2 * n) ≠ 0 ∧
      HasDerivAt (fun v => P.pow (a + b * I.arctan (c * P.pow v n)) p)
        (b * c * n * p * (P.pow t n * P.pow (a + b * I.arctan (c * P.pow t n)) (p + -1) * (1 + c ^ 2 * P.pow t (2 * n))⁻¹) * t⁻¹) t := by
  obtain ⟨-, h2, -, h4⟩ := L.monomial c h
  obtain ⟨g1, g2, g3⟩ := L.hasDerivAt_arctan_power A h4 hA hP
  have e : 1 + c ^ 2 * P.pow t (2 * n) = 1 + (c * P.pow t n) ^ 2 := by rw [h2]; ring
  rw [e]
  exact ⟨g1, g2, g3.congr_deriv (by ring)⟩

/-- The derivative of `(a + b arctan (1/(c x^n)))^p`. -/
theorem Laws.arccot_monomial (L : Laws I P) (A : ArctanCalc I) {a b c n p t : 𝕜} (h : P.powDefined t n) (w0 : c * P.pow t n ≠ 0)
    (hA : I.arctanDefined (c * P.pow t n)⁻¹) (hP : P.powDefined (a + b * I.arctan (c * P.pow t n)⁻¹) p) :
    P.powDefined (a + b * I.arctan (c * P.pow t n)⁻¹) (p + -1) ∧ 1 + c ^ 2 * P.pow t (2 * n) ≠ 0 ∧
      HasDerivAt (fun v => P.pow (a + b * I.arctan (c * P.pow v n)⁻¹) p)
        (-(b * c * n * p * (P.pow t n * P.pow (a + b * I.arctan (c * P.pow t n)⁻¹) (p + -1) * (1 + c ^ 2 * P.pow t (2 * n))⁻¹) *
          t⁻¹)) t := by
  obtain ⟨-, h2, -, h4⟩ := L.monomial c h
  obtain ⟨g1, g2, g3⟩ := L.hasDerivAt_arctan_power A (h4.fun_inv w0) hA hP
  have e : 1 + c ^ 2 * P.pow t (2 * n) = 1 + (c * P.pow t n) ^ 2 := by rw [h2]; ring
  have e2 : 1 + (c * P.pow t n)⁻¹ ^ 2 = (1 + (c * P.pow t n) ^ 2) * ((c * P.pow t n) ^ 2)⁻¹ := by
    generalize c * P.pow t n = w at w0
    field_simp
    ring
  have g4 : 1 + (c * P.pow t n) ^ 2 ≠ 0 := fun h => g2 (by rw [e2, h, zero_mul])
  rw [e]
  refine ⟨g1, g4, g3.congr_deriv ?_⟩
  rw [e2]
  generalize P.pow (a + b * I.arctan (c * P.pow t n)⁻¹) (p + -1) = q
  obtain ⟨w, hw⟩ : ∃ w, w = c * P.pow t n := ⟨_, rfl⟩
  have e3 : c * (n * (P.pow t n * t⁻¹)) = n * w * t⁻¹ := by rw [hw]; ring
  have e4 : b * c * n * p * (P.pow t n * q * (1 + w ^ 2)⁻¹) * t⁻¹ = b * n * p * (w * q * (1 + w ^ 2)⁻¹) * t⁻¹ := by rw [hw]; ring
  rw [e3, ← hw, e4]
  rw [← hw] at w0 g4
  field_simp

end

/-- `1 - i c` is off the cut if `c²` is a real number greater than `-1`. -/
theorem one_sub_I_mul_mem {E : Ext ℂ} {c : ℂ} (h : (Interp.complex.withExt E).lt 0 (1 + c ^ 2)) :
    1 + -1 * Complex.I * c ∈ Complex.slitPlane := by
  have h1 : (1 + c ^ 2).im = 0 := by simpa using h.2.1
  have h2 : 0 < (1 + c ^ 2).re := by simpa using h.2.2
  simp only [Complex.add_im, Complex.add_re, Complex.one_im, Complex.one_re, sq, Complex.mul_im, Complex.mul_re] at h1 h2
  by_cases h3 : c.re = 0
  · refine .inl ?_
    have h4 : (1 + -1 * Complex.I * c).re = 1 + c.im := by simp
    rw [h4]
    rw [h3] at h2
    nlinarith
  · refine .inr ?_
    have h4 : (1 + -1 * Complex.I * c).im = -c.re := by simp
    rw [h4]
    exact neg_ne_zero.2 h3

variable {E : Ext ℂ} {cs : List Cond} {F z : Expr}

/-- The two cuts of an arctangent whose argument is constant and off them, or varies. -/
theorem cutThin_arctan_or (h : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs →
      (∃ ds : List Cond, (∀ c ∈ ds, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) ∧
        ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env ds → ∀ t : ℂ,
          Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) F → ∃ z' : ℂ,
            Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) z ∧
            HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) z) z' t ∧ z' ≠ 0) ∨
      ∀ t : ℂ, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) F →
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) z ∧
          (Interp.complex.withExt E).lt 0 (1 + val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) z ^ 2)) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F [.app2 .add (.int 1) (.pow z (.int 2))] ∧
      (E.head ⟨"nums1", "i"⟩ [] = Complex.I → E.headDefined ⟨"nums1", "i"⟩ [] →
        CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
          [.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) z)]) := by
  refine ⟨cutThin_or fun env hc => ?_, fun hi hi' => cutThin_or fun env hc => ?_⟩
  · rcases h env hc with ⟨ds, h1, h2⟩ | h1
    · exact .inl ⟨ds, h1, cutThin_arctan_of_deriv h2⟩
    · refine .inr fun t ht => ⟨by simp [Dom, (h1 t ht).1], ?_⟩
      simpa [val] using slitPlane_of_gt (h1 t ht).2
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have e : ∀ env : String → ℂ, val (Interp.complex.withExt E) (PowerExt.complexWith E) env (.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) z)) =
          1 + -1 * Complex.I * val (Interp.complex.withExt E) (PowerExt.complexWith E) env z := fun env => by
      read_rule
      simp [hi]
    have d : ∀ env : String → ℂ, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) env z →
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) env (.app2 .add (.int 1)
          (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) z)) := fun env h => by
      read_rule
      simp [hi', h]
    rcases h env hc with ⟨ds, h1, h2⟩ | h1
    · refine .inl ⟨ds, h1, cutThin_of_deriv fun env hc t ht => ?_⟩
      obtain ⟨z', h3, h4, h5⟩ := h2 env hc t ht
      simp only [e]
      exact ⟨_, d _ h3, (h4.const_mul _).const_add _, by simp [h5]⟩
    · refine .inr fun t ht => ⟨d _ (h1 t ht).1, ?_⟩
      rw [e]
      exact one_sub_I_mul_mem (h1 t ht).2

/-- The cuts of `arctan (c x^n)`. -/
theorem cutThin_arctan_monomial
    (hc : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs →
      env "n" ≠ 0 ∨ (Interp.complex.withExt E).lt 0 (1 + env "c" ^ 2))
    (hF : ∀ (env : String → ℂ) (t : ℂ), Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) F →
      (PowerExt.complexWith E).powDefined t (env "n")) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
        [.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2))] ∧
      (E.head ⟨"nums1", "i"⟩ [] = Complex.I → E.headDefined ⟨"nums1", "i"⟩ [] →
        CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
          [.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))
            (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]) := by
  have L := Laws.complexWith E
  refine cutThin_arctan_or fun env hcs => ?_
  by_cases c0 : env "c" = 0
  · refine .inr fun t ht => ?_
    have hx := hF env t ht
    read_rule
    simp only [c0, zero_mul]
    exact ⟨hx, by simp, by simp, by simp⟩
  by_cases n0 : env "n" = 0
  · refine .inr fun t ht => ?_
    have hx := hF env t ht
    have h1 : (PowerExt.complexWith E).pow t 0 = 1 := by simpa using L.pow.pow_int t 0
    have h2 := (hc env hcs).resolve_left (not_not.2 n0)
    read_rule
    rw [n0] at hx ⊢
    rw [h1, mul_one]
    exact ⟨hx, h2⟩
  · refine .inl ⟨[.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)], by simp [CondF, DefinedF, evalF, c0, n0], fun env h t ht => ?_⟩
    have hx := hF env t ht
    read_rule at h ⊢
    obtain ⟨-, -, t0, h4⟩ := L.monomial (env "c") hx
    exact ⟨_, hx, h4, mul_ne_zero h.1 (mul_ne_zero h.2 (mul_ne_zero (L.alg.ne_zero _ _ hx) (inv_ne_zero t0)))⟩

/-- The cuts of `arctan (1/(c x^n))`. -/
theorem cutThin_arccot_monomial
    (hc : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs →
      env "n" ≠ 0 ∨ (Interp.complex.withExt E).lt 0 (1 + (env "c")⁻¹ ^ 2))
    (hF : ∀ (env : String → ℂ) (t : ℂ), Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) F →
      (PowerExt.complexWith E).powDefined t (env "n") ∧ env "c" * (PowerExt.complexWith E).pow t (env "n") ≠ 0) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
        [.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))) (.int 2))] ∧
      (E.head ⟨"nums1", "i"⟩ [] = Complex.I → E.headDefined ⟨"nums1", "i"⟩ [] →
        CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
          [.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))
            (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))]) := by
  have L := Laws.complexWith E
  refine cutThin_arctan_or fun env hcs => ?_
  by_cases n0 : env "n" = 0
  · refine .inr fun t ht => ?_
    obtain ⟨hx, w0⟩ := hF env t ht
    have h1 : (PowerExt.complexWith E).pow t 0 = 1 := by simpa using L.pow.pow_int t 0
    have h2 := (hc env hcs).resolve_left (not_not.2 n0)
    read_rule
    rw [n0] at hx w0 ⊢
    rw [h1, mul_one] at w0 ⊢
    exact ⟨⟨hx, w0⟩, h2⟩
  · refine .inl ⟨[.ne (.var "n") (.int 0)], by simp [CondF, DefinedF, evalF, n0], fun env h t ht => ?_⟩
    obtain ⟨hx, w0⟩ := hF env t ht
    read_rule at h ⊢
    obtain ⟨-, -, t0, h4⟩ := L.monomial (env "c") hx
    exact ⟨_, ⟨hx, w0⟩, h4.fun_inv w0, div_ne_zero (neg_ne_zero.2 (mul_ne_zero (left_ne_zero_of_mul w0)
      (mul_ne_zero h (mul_ne_zero (L.alg.ne_zero _ _ hx) (inv_ne_zero t0))))) (pow_ne_zero _ w0)⟩

theorem slitPlane_inv {z : ℂ} (h : z ∈ Complex.slitPlane) : z⁻¹ ∈ Complex.slitPlane := by
  have h1 := Complex.normSq_pos.2 (Complex.slitPlane_ne_zero h)
  rcases h with h | h
  · exact .inl (by rw [Complex.inv_re]; exact div_pos h h1)
  · exact .inr (by rw [Complex.inv_im]; exact div_ne_zero (neg_ne_zero.2 h) h1.ne')

/-- `arctanh (1 - 2/(1 + w))` has a value where `w` is off the negative real axis, and its derivative is `w'/(2 w)`. -/
theorem arctanh_moebius (E : Ext ℂ) {w : ℂ → ℂ} {w' t : ℂ} (hw : HasDerivAt w w' t) (h : w t ∈ Complex.slitPlane) :
    1 + w t ≠ 0 ∧ (Interp.complex.withExt E).fnDefined .arctanh (1 + -2 * (1 + w t)⁻¹) ∧
      HasDerivAt (fun v => (Interp.complex.withExt E).fn .arctanh (1 + -2 * (1 + w v)⁻¹)) (w' * (2 * w t)⁻¹) t := by
  have w0 := Complex.slitPlane_ne_zero h
  have add : ∀ {z : ℂ}, z ∈ Complex.slitPlane → 1 + z ∈ Complex.slitPlane := fun {z} hz => by
    rcases hz with hz | hz
    · exact .inl (by simp only [Complex.add_re, Complex.one_re]; linarith)
    · exact .inr (by simpa using hz)
  have half : ∀ {z : ℂ}, z ∈ Complex.slitPlane → 2 * (1 + z)⁻¹ ∈ Complex.slitPlane := fun {z} hz => by
    have h1 := slitPlane_inv (add hz)
    rcases h1 with h1 | h1
    · exact .inl (by simpa using h1)
    · exact .inr (by simpa using h1)
  have n1 := Complex.slitPlane_ne_zero (add h)
  have h1 : 1 - (1 + -2 * (1 + w t)⁻¹) ∈ Complex.slitPlane := by
    have := half h
    convert this using 1
    ring
  have h2 : 1 + (1 + -2 * (1 + w t)⁻¹) ∈ Complex.slitPlane := by
    have := half (slitPlane_inv h)
    convert this using 1
    have n2 : w t + 1 ≠ 0 := by rwa [add_comm]
    field_simp
    ring
  refine ⟨n1, ⟨h2, h1⟩, (HasDerivAt.comp t (InvCalc.complex.arctanh _ ⟨h2, h1⟩)
    ((((hw.const_add 1).fun_inv n1).const_mul (-2)).const_add 1)).congr_deriv ?_⟩
  have e : 1 - (1 + -2 * (1 + w t)⁻¹) ^ 2 = 4 * w t * ((1 + w t) ^ 2)⁻¹ := by
    field_simp
    ring
  rw [e]
  field_simp
  ring

/-- The same for `arctanh (1/(1 - 2/(1 + w)))`, where `-w` is off the negative real axis. -/
theorem arccoth_moebius (E : Ext ℂ) {w : ℂ → ℂ} {w' t : ℂ} (hw : HasDerivAt w w' t) (h : -w t ∈ Complex.slitPlane) (h1 : 1 + w t ≠ 0)
    (h2 : w t ≠ 1) :
    1 + -2 * (1 + w t)⁻¹ ≠ 0 ∧ (Interp.complex.withExt E).fnDefined .arctanh (1 + -2 * (1 + w t)⁻¹)⁻¹ ∧
      HasDerivAt (fun v => (Interp.complex.withExt E).fn .arctanh (1 + -2 * (1 + w v)⁻¹)⁻¹) (w' * (2 * w t)⁻¹) t := by
  have e : ∀ z : ℂ, 1 + z ≠ 0 → z ≠ 1 → 1 + -2 * (1 + z)⁻¹ ≠ 0 ∧ (1 + -2 * (1 + z)⁻¹)⁻¹ = 1 + -2 * (1 + -z)⁻¹ := fun z h1 h2 => by
    have h3 : z - 1 ≠ 0 := sub_ne_zero.2 h2
    have h4 : 1 + -z ≠ 0 := fun h => h3 (by linear_combination -h)
    have h5 : 1 + -2 * (1 + z)⁻¹ = (z - 1) * (1 + z)⁻¹ := by
      field_simp
      ring
    rw [h5]
    refine ⟨mul_ne_zero h3 (inv_ne_zero h1), ?_⟩
    rw [mul_inv, inv_inv]
    field_simp
    ring
  obtain ⟨-, k2, k3⟩ := arctanh_moebius E hw.fun_neg h
  refine ⟨(e _ h1 h2).1, by rwa [(e _ h1 h2).2], (k3.congr_of_eventuallyEq ?_).congr_deriv (by rw [mul_neg, inv_neg]; ring)⟩
  filter_upwards [(hw.continuousAt.const_add 1).eventually_ne h1, hw.continuousAt.eventually_ne h2] with v n1 n2
  rw [(e _ n1 n2).2]

end OSR.Toolkit
