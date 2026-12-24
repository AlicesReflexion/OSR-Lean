module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionDerivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # One integral at `arctan w` or `arctanh w`

`Laws.subst_one` proves a rule `∫ F dx = c (∫ H dy)[y = g(x)]` from the values of the parts at one
point, for any `H`.  `CosArctan` and `CoshArctanh` give `cos² (arctan w) = 1/(1 + w²)` and
`cosh² (arctanh w) = 1/(1 - w²)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x n : String}
  {cs : List Cond} {F G H g : Expr}

/-- The conditions as the simplified statement reads them. -/
theorem Laws.conds (L : Laws I P) {env : String → 𝕜} :
    ∀ {cs : List Cond}, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs
  | [], _ => trivial
  | c :: _, h => ⟨(L.cond env c).1 (h c (by simp)), L.conds fun d hd => h d (by simp [hd])⟩

theorem Laws.subst_one [CompleteSpace 𝕜] (L : Laws I P)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∃ (c : 𝕜) (y : 𝕜 → 𝕜),
      (∀ v, val I P (Function.update env x v) g = y v) ∧ ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F) → ∃ g' : 𝕜,
        Dom I P (Function.update env x t) g ∧ HasStrictDerivAt y g' t ∧ g' ≠ 0 ∧
        Dom I P (Function.update env x (y t)) H ∧
        val I P (Function.update env x t) F =
          c * (val I P (Function.update env x (y t)) H * g') ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          Dom I P (substEnvF I P env [n] [(n, g)] Φ x t) G ∧
          val I P (substEnvF I P env [n] [(n, g)] Φ x t) G = c * Φ n (y t)) :
    AntiderivSubstHoldsF I P x cs F G [(n, H)] [(n, g)] := by
  intro env hcs t hF
  obtain ⟨c, y, hy, h⟩ := h env (L.conds hcs)
  have hy' : ∀ v, evalF I P (Function.update env x v) g = y v := fun v => (L.read _ _).1.trans (hy v)
  have hat : ∀ v, substAtF I P env [(n, g)] x n v = y v := fun v => by simp [substAtF, hy']
  have hF' : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F :=
    hF.mono fun v hv => (L.read _ _).2.1 hv
  have h1 := hF'.eventually_nhds.mono fun v hv => h v hv
  obtain ⟨g', a1, a2, a3, a4, a5, a6⟩ := h t hF'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨h1.mono fun v hv => ?_, ?_⟩⟩
  · obtain rfl : i = (n, H) := by simpa using hi
    refine ⟨h1.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      obtain ⟨-, b1, -⟩ := hv
      exact (L.read _ _).2.2 b1
    · rw [hat, ← a2.map_nhds_eq a3]
      refine h1.mono fun v hv => ?_
      obtain ⟨-, -, -, -, b4, -⟩ := hv
      exact (L.read _ _).2.2 b4
  · obtain ⟨-, -, -, -, -, -, b6⟩ := hv
    exact (L.read _ _).2.2 (b6 Φ).1
  · have hΦ := hΦ (n, H) (by simp)
    simp only [hat] at hΦ
    have := (hΦ.comp t a2.hasDerivAt).const_mul c
    rw [(L.read _ H).1, ← a5, ← (L.read _ F).1] at this
    refine this.congr_of_eventuallyEq (h1.mono fun v hv => ?_)
    obtain ⟨-, -, -, -, -, -, b6⟩ := hv
    exact (L.read _ _).1.trans (b6 Φ).2
end

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜}

/-- The arctangent has a strict derivative, and its cosine is known. -/
structure CosArctan (I : Interp 𝕜) : Prop extends ArctanCalc I where
  cos : ∀ w, I.arctanDefined w → I.cos (I.arctan w) ^ 2 * (1 + w ^ 2) = 1

/-- The same for the hyperbolic tangent. -/
structure CoshArctanh (I : Interp 𝕜) : Prop extends InvCalc I where
  cosh : ∀ w, I.fnDefined .arctanh w → I.fn .cosh (I.fn .arctanh w) ^ 2 * (1 - w ^ 2) = 1

theorem CosArctan.strict (C : CosArctan I) {w : 𝕜} (h : I.arctanDefined w) :
    HasStrictDerivAt I.arctan (1 + w ^ 2)⁻¹ w := by
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((C.nhds w h).mono fun v hv => C.arctan v hv) ?_
  exact ((continuous_const.add (continuous_pow 2)).continuousAt).inv₀ (C.ne w h)

theorem CoshArctanh.strict (C : CoshArctanh I) {w : 𝕜} (h : I.fnDefined .arctanh w) :
    HasStrictDerivAt (I.fn .arctanh) (1 - w ^ 2)⁻¹ w := by
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((C.arctanh_nhds w h).mono fun v hv => C.arctanh v hv) ?_
  exact ((continuous_const.sub (continuous_pow 2)).continuousAt).inv₀ (C.arctanh_ne w h)

/-- Where `z^(-1)` has a value, `z ≠ 0`. -/
theorem Laws.ne_of_inv {P : PowerExt I} (L : Laws I P) {z : 𝕜}
    (h : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z (-1)) : z ≠ 0 := by
  rcases h with ⟨n, hn, h⟩ | h
  · rw [toInt?_neg_one] at hn
    exact h (by simp at hn; omega)
  · exact L.pow.ne_zero _ _ h

theorem Laws.pow_two_defined {P : PowerExt I} (L : Laws I P) (z : 𝕜) :
    ((∃ n, I.toInt? 2 = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z 2) ↔ True := by
  exact iff_true_intro (.inl ⟨2, by simp, by omega⟩)

theorem Laws.pow_neg_one_defined {P : PowerExt I} (L : Laws I P) (z : 𝕜) :
    ((∃ n, I.toInt? (-1) = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z (-1)) ↔ z ≠ 0 :=
  ⟨L.ne_of_inv, fun h => .inl ⟨-1, toInt?_neg_one I, fun _ => h⟩⟩

/-- The derivative of `(a + b x)⁻¹`. -/
theorem hasStrictDerivAt_affine_inv {a b x : 𝕜} (h : a + b * x ≠ 0) :
    HasStrictDerivAt (fun x => (a + b * x)⁻¹) (-((a + b * x) ^ 2)⁻¹ * b) x :=
  HasStrictDerivAt.comp x (hasStrictDerivAt_inv h) (hasStrictDerivAt_affine a b x)

theorem CosArctan.sec (C : CosArctan I) (A : FunCalc I) {w : 𝕜} (h : I.arctanDefined w) :
    I.fnDefined .sec (I.arctan w) ∧ I.fn .sec (I.arctan w) ^ 2 = 1 + w ^ 2 := by
  have h1 := C.cos w h
  have h2 : I.cos (I.arctan w) ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
  refine ⟨A.sec_of _ h2, ?_⟩
  rw [A.sec_eq, inv_pow]
  exact inv_eq_of_mul_eq_one_right h1

theorem CosArctan.csc (C : CosArctan I) (A : FunCalc I) {w : 𝕜} (h : I.arctanDefined w⁻¹)
    (h0 : w ≠ 0) : I.fnDefined .csc (I.arctan w⁻¹) ∧ I.fn .csc (I.arctan w⁻¹) ^ 2 = 1 + w ^ 2 := by
  have h1 := C.cos _ h
  have h3 := A.sq (I.arctan w⁻¹)
  have h4 : I.sin (I.arctan w⁻¹) ^ 2 * (1 + w ^ 2) = 1 := by
    have h5 : I.cos (I.arctan w⁻¹) ^ 2 * (w ^ 2 + 1) = w ^ 2 := by
      have h6 : w⁻¹ ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
      linear_combination w ^ 2 * h1 - I.cos (I.arctan w⁻¹) ^ 2 * h6
    linear_combination (1 + w ^ 2) * h3 - h5
  have h2 : I.sin (I.arctan w⁻¹) ≠ 0 := fun h0 => by rw [h0] at h4; simp at h4
  refine ⟨A.csc_of _ h2, ?_⟩
  rw [A.csc_eq, inv_pow]
  exact inv_eq_of_mul_eq_one_right h4

theorem CoshArctanh.sech (C : CoshArctanh I) (A : FunCalc I) {w : 𝕜} (h : I.fnDefined .arctanh w) :
    I.fnDefined .sech (I.fn .arctanh w) ∧ I.fn .sech (I.fn .arctanh w) ^ 2 = 1 - w ^ 2 := by
  have h1 := C.cosh w h
  have h2 : I.fn .cosh (I.fn .arctanh w) ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
  refine ⟨A.sech_of _ h2, ?_⟩
  rw [A.sech_eq, inv_pow]
  exact inv_eq_of_mul_eq_one_right h1

theorem CoshArctanh.csch (C : CoshArctanh I) (A : FunCalc I) {w : 𝕜}
    (h : I.fnDefined .arctanh w⁻¹) (h0 : w ≠ 0) :
    I.fnDefined .csch (I.fn .arctanh w⁻¹) ∧
      -1 * I.fn .csch (I.fn .arctanh w⁻¹) ^ 2 = 1 - w ^ 2 := by
  have h1 := C.cosh _ h
  have h3 := A.hsq (I.fn .arctanh w⁻¹)
  have h4 : I.fn .sinh (I.fn .arctanh w⁻¹) ^ 2 * (w ^ 2 - 1) = 1 := by
    have h5 : I.fn .cosh (I.fn .arctanh w⁻¹) ^ 2 * (w ^ 2 - 1) = w ^ 2 := by
      have h6 : w⁻¹ ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
      linear_combination w ^ 2 * h1 + I.fn .cosh (I.fn .arctanh w⁻¹) ^ 2 * h6
    linear_combination h5 - (w ^ 2 - 1) * h3
  have h2 : I.fn .sinh (I.fn .arctanh w⁻¹) ≠ 0 := fun h0 => by rw [h0] at h4; simp at h4
  refine ⟨A.csch_of _ h2, ?_⟩
  rw [A.csch_eq, inv_pow, inv_eq_of_mul_eq_one_right h4]
  ring
end

theorem CosArctan.realWith (E : Ext ℝ) : CosArctan (Interp.real.withExt E) where
  toArctanCalc := ArctanCalc.realWith E
  cos w _ := by
    change Real.cos (Real.arctan w) ^ 2 * (1 + w ^ 2) = 1
    rw [Real.cos_sq_arctan]
    have : 1 + w ^ 2 ≠ 0 := by positivity
    field_simp

theorem CosArctan.offLog (E : Ext ℂ) : CosArctan (offLog E) where
  toArctanCalc := ArctanCalc.offLog E
  cos w h := by
    change Complex.cos (Complex.arctan w) ^ 2 * (1 + w ^ 2) = 1
    have h0 : 1 + w ^ 2 ≠ 0 := (ArctanCalc.offLog E).ne w h
    have h1 : w ≠ Complex.I := fun h => h0 (by rw [h, Complex.I_sq]; ring)
    have h2 : w ≠ -Complex.I := fun h => h0 (by rw [h, neg_sq, Complex.I_sq]; ring)
    have h3 := Complex.tan_arctan h1 h2
    have h4 : Complex.cos (Complex.arctan w) ≠ 0 := fun h => by
      rw [Complex.tan_eq_sin_div_cos, h, div_zero] at h3
      rw [← h3] at h
      simp [Complex.arctan] at h
    rw [Complex.tan_eq_sin_div_cos, div_eq_iff h4] at h3
    have h5 := Complex.sin_sq_add_cos_sq (Complex.arctan w)
    rw [h3] at h5
    linear_combination h5

theorem CoshArctanh.realWith (E : Ext ℝ) : CoshArctanh (Interp.real.withExt E) where
  toInvCalc := InvCalc.realWith E
  cosh w h := by
    change Real.cosh (Real.artanh w) ^ 2 * (1 - w ^ 2) = 1
    have h3 := Real.tanh_artanh h
    have h4 := (Real.cosh_pos (Real.artanh w)).ne'
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff h4] at h3
    have h5 := Real.cosh_sq (Real.artanh w)
    rw [h3] at h5
    linear_combination h5

theorem CoshArctanh.complexWith (E : Ext ℂ) : CoshArctanh (Interp.complex.withExt E) where
  toInvCalc := InvCalc.complexWith E
  cosh w h := by
    change Complex.cosh (FnC.arctanh w) ^ 2 * (1 - w ^ 2) = 1
    have h1 : 1 + w ≠ 0 := Complex.slitPlane_ne_zero h.1
    have h2 : 1 - w ≠ 0 := Complex.slitPlane_ne_zero h.2
    have e : Complex.exp (2 * FnC.arctanh w) = (1 + w) / (1 - w) := by
      rw [FnC.arctanh, mul_div_cancel₀ _ two_ne_zero, Complex.exp_sub, Complex.exp_log h1,
        Complex.exp_log h2]
    have e1 : Complex.cosh (FnC.arctanh w) ^ 2 * 4 =
        Complex.exp (2 * FnC.arctanh w) + 2 + (Complex.exp (2 * FnC.arctanh w))⁻¹ := by
      rw [Complex.cosh, two_mul, Complex.exp_add, Complex.exp_neg]
      have := Complex.exp_ne_zero (FnC.arctanh w)
      field_simp
      ring
    rw [e] at e1
    have e2 : Complex.cosh (FnC.arctanh w) ^ 2 =
        ((1 + w) / (1 - w) + 2 + ((1 + w) / (1 - w))⁻¹) / 4 := by rw [← e1]; ring
    rw [e2]
    field_simp
    ring

end OSR.Toolkit
