module

public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-!
# Reduction formulas with the derivative of an arbitrary function

The integrand contains `f (u x)` for an arbitrary function `u` and an elementary `f`, and the result
contains `u'`.  `Invertible f D`: where `D` holds, `f` has a differentiable left inverse; so `u` is
differentiable where `f (u x)` is.
-/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `f`, where `D` holds, has a left inverse that is differentiable at the values of `f`. -/
def Invertible (f : 𝕜 → 𝕜) (D : 𝕜 → Prop) : Prop :=
  ∃ g : 𝕜 → 𝕜, ∀ z, D z → g (f z) = z ∧ DifferentiableAt 𝕜 g (f z)

/-- If `f ∘ u` is differentiable, so is `u`. -/
theorem Invertible.inner {f u : 𝕜 → 𝕜} {D : 𝕜 → Prop} {t : 𝕜} (h : Invertible f D)
    (hD : ∀ᶠ v in 𝓝 t, D (u v)) (hu : DifferentiableAt 𝕜 (fun v => f (u v)) t) :
    DifferentiableAt 𝕜 u t := by
  obtain ⟨g, hg⟩ := h
  exact ((hg _ hD.self_of_nhds).2.comp t hu).congr_of_eventuallyEq
    (hD.mono fun v hv => (hg _ hv).1.symm)

theorem Invertible.lnReal (E : Ext ℝ) :
    Invertible (Interp.real.withExt E).ln (Interp.real.withExt E).lnDefined :=
  ⟨Real.exp, fun _ hz => ⟨Real.exp_log hz, Real.differentiableAt_exp⟩⟩

theorem Invertible.arctanReal (E : Ext ℝ) :
    Invertible (Interp.real.withExt E).arctan (Interp.real.withExt E).arctanDefined :=
  ⟨Real.tan, fun z _ => ⟨Real.tan_arctan z,
    Real.differentiableAt_tan.2 (Real.cos_arctan_pos z).ne'⟩⟩

theorem Invertible.arctanhReal (E : Ext ℝ) :
    Invertible ((Interp.real.withExt E).fn .arctanh) ((Interp.real.withExt E).fnDefined .arctanh) :=
  ⟨Real.tanh, fun _ hz => ⟨Real.tanh_artanh hz, by
    rw [show Real.tanh = fun v => Real.sinh v / Real.cosh v from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.differentiable_sinh.differentiableAt.fun_div
      Real.differentiable_cosh.differentiableAt (Real.cosh_pos _).ne'⟩⟩

theorem Invertible.arcsinhReal (E : Ext ℝ) :
    Invertible ((Interp.real.withExt E).fn .arcsinh) ((Interp.real.withExt E).fnDefined .arcsinh) :=
  ⟨Real.sinh, fun z _ => ⟨Real.sinh_arsinh z, Real.differentiable_sinh.differentiableAt⟩⟩

theorem sqrt_sq (z : ℂ) : FnC.sqrt z ^ 2 = z := by
  simp [FnC.sqrt]

/-- The value of `(e^w - e^(-w)) / 2` and `(e^w + e^(-w)) / 2` at `w = log a`, where `a b = 1`. -/
theorem exp_log_pair {a b : ℂ} (h : a * b = 1) :
    Complex.exp (Complex.log a) = a ∧ Complex.exp (-Complex.log a) = b := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h
  refine ⟨Complex.exp_log ha, ?_⟩
  rw [Complex.exp_neg, Complex.exp_log ha]
  exact inv_eq_of_mul_eq_one_right h

theorem Invertible.arctanhComplex (E : Ext ℂ) :
    Invertible ((Interp.complex.withExt E).fn .arctanh)
      ((Interp.complex.withExt E).fnDefined .arctanh) := by
  refine ⟨fun w => (Complex.exp (2 * w) - 1) / (Complex.exp (2 * w) + 1), fun z hz => ?_⟩
  have h1 : 1 + z ≠ 0 := Complex.slitPlane_ne_zero hz.1
  have h2 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz.2
  have e : Complex.exp (2 * FnC.arctanh z) = (1 + z) / (1 - z) := by
    rw [FnC.arctanh, mul_div_cancel₀ _ two_ne_zero, Complex.exp_sub, Complex.exp_log h1,
      Complex.exp_log h2]
  have e1 : Complex.exp (2 * FnC.arctanh z) + 1 = 2 / (1 - z) := by rw [e]; field_simp; ring
  have e2 : Complex.exp (2 * FnC.arctanh z) + 1 ≠ 0 := e1 ▸ div_ne_zero two_ne_zero h2
  constructor
  · change (Complex.exp (2 * FnC.arctanh z) - 1) / (Complex.exp (2 * FnC.arctanh z) + 1) = z
    rw [e1, e]; field_simp; ring
  · change DifferentiableAt ℂ _ (FnC.arctanh z)
    have h : DifferentiableAt ℂ (fun w => Complex.exp (2 * w)) (FnC.arctanh z) := by fun_prop
    exact (h.sub_const 1).fun_div (h.add_const 1) e2

theorem Invertible.arcsinhComplex (E : Ext ℂ) :
    Invertible ((Interp.complex.withExt E).fn .arcsinh)
      ((Interp.complex.withExt E).fnDefined .arcsinh) := by
  refine ⟨Complex.sinh, fun z _ => ⟨?_, Complex.differentiable_sinh.differentiableAt⟩⟩
  have h := exp_log_pair (a := z + FnC.sqrt (z ^ 2 + 1)) (b := FnC.sqrt (z ^ 2 + 1) - z)
    (by linear_combination sqrt_sq (z ^ 2 + 1))
  change Complex.sinh (Complex.log (z + FnC.sqrt (z ^ 2 + 1))) = z
  rw [Complex.sinh, h.1, h.2]
  ring

theorem sin_arcsin (z : ℂ) : Complex.sin (FnC.arcsin z) = z := by
  have h := exp_log_pair (a := Complex.I * z + FnC.sqrt (1 - z ^ 2))
    (b := FnC.sqrt (1 - z ^ 2) - Complex.I * z)
    (by linear_combination sqrt_sq (1 - z ^ 2) - z ^ 2 * Complex.I_sq)
  rw [FnC.arcsin, Complex.sin]
  generalize Complex.log (Complex.I * z + FnC.sqrt (1 - z ^ 2)) = w at h ⊢
  have e1 : -(-Complex.I * w) * Complex.I = -w := by linear_combination w * Complex.I_sq
  have e2 : -Complex.I * w * Complex.I = w := by linear_combination -w * Complex.I_sq
  rw [e1, e2, h.1, h.2]
  linear_combination -z * Complex.I_sq

theorem Invertible.arcsinComplex (E : Ext ℂ) :
    Invertible ((Interp.complex.withExt E).fn .arcsin)
      ((Interp.complex.withExt E).fnDefined .arcsin) :=
  ⟨Complex.sin, fun z _ => ⟨sin_arcsin z, Complex.differentiable_sin.differentiableAt⟩⟩

theorem Invertible.arccosComplex (E : Ext ℂ) :
    Invertible ((Interp.complex.withExt E).fn .arccos)
      ((Interp.complex.withExt E).fnDefined .arccos) :=
  ⟨Complex.cos, fun z _ => ⟨(Complex.cos_pi_div_two_sub _).trans (sin_arcsin z),
    Complex.differentiable_cos.differentiableAt⟩⟩

theorem Invertible.arccoshComplex (E : Ext ℂ) :
    Invertible ((Interp.complex.withExt E).fn .arccosh)
      ((Interp.complex.withExt E).fnDefined .arccosh) := by
  refine ⟨Complex.cosh, fun z _ => ⟨?_, Complex.differentiable_cosh.differentiableAt⟩⟩
  have h := exp_log_pair (a := z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1))
    (b := z - FnC.sqrt (z - 1) * FnC.sqrt (z + 1)) (by
      linear_combination -FnC.sqrt (z + 1) ^ 2 * sqrt_sq (z - 1) - (z - 1) * sqrt_sq (z + 1))
  change Complex.cosh (Complex.log (z + FnC.sqrt (z - 1) * FnC.sqrt (z + 1))) = z
  rw [Complex.cosh, h.1, h.2]
  ring

variable {I : Interp 𝕜}

/-- What `calculus1#diff[u, x]` gives where `u` is defined around `t` and differentiable. -/
theorem ReadsDerivative.at (rd : ReadsDerivative I) {f : String} {t : 𝕜}
    (hd : ∀ᶠ v in 𝓝 t, I.ext.fnDefined f [v]) (h : DifferentiableAt 𝕜 (fun v => I.ext.fn f [v]) t) :
    ((∃ v, I.ext.fnDefined f [v]) ∧ I.ext.bindDefined ⟨"calculus1", "diff"⟩
        [⟨fun v => I.ext.fn f [v], fun v => I.ext.fnDefined f [v]⟩] [t]) ∧
      HasDerivAt (fun v => I.ext.fn f [v])
        (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn f [v]] [t]) t :=
  ⟨⟨⟨t, hd.self_of_nhds⟩, (rd.dom _ _).2 ⟨hd, h⟩⟩, by rw [rd.val]; exact h.hasDerivAt⟩

/-- A function `u` around a point where the integrand has the factor `f (u x)`. -/
theorem ReadsDerivative.inner (rd : ReadsDerivative I) {h : 𝕜 → 𝕜} {D : 𝕜 → Prop} {f : String} {t :
    𝕜}
    (hi : Invertible h D) (hD : ∀ᶠ v in 𝓝 t, I.ext.fnDefined f [v] ∧ D (I.ext.fn f [v]))
    (hd : DifferentiableAt 𝕜 (fun v => h (I.ext.fn f [v])) t) :
    ((∃ v, I.ext.fnDefined f [v]) ∧ I.ext.bindDefined ⟨"calculus1", "diff"⟩
        [⟨fun v => I.ext.fn f [v], fun v => I.ext.fnDefined f [v]⟩] [t]) ∧
      HasDerivAt (fun v => I.ext.fn f [v])
        (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn f [v]] [t]) t ∧
      ∀ᶠ v in 𝓝 t, I.ext.fnDefined f [v] :=
  have h1 := hD.mono fun _ h => h.1
  have h2 := rd.at h1 (hi.inner (hD.mono fun _ h => h.2) hd)
  ⟨h2.1, h2.2, h1⟩

/-- The same with the factor `f (1 / u x)`. -/
theorem ReadsDerivative.inner_inv (rd : ReadsDerivative I) {h : 𝕜 → 𝕜} {D : 𝕜 → Prop} {f : String}
    {t : 𝕜} (hi : Invertible h D)
    (hD : ∀ᶠ v in 𝓝 t, (I.ext.fnDefined f [v] ∧ I.ext.fn f [v] ≠ 0) ∧ D (I.ext.fn f [v])⁻¹)
    (hd : DifferentiableAt 𝕜 (fun v => h (I.ext.fn f [v])⁻¹) t) :
    ((∃ v, I.ext.fnDefined f [v]) ∧ I.ext.bindDefined ⟨"calculus1", "diff"⟩
        [⟨fun v => I.ext.fn f [v], fun v => I.ext.fnDefined f [v]⟩] [t]) ∧
      HasDerivAt (fun v => I.ext.fn f [v])
        (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn f [v]] [t]) t ∧
      ∀ᶠ v in 𝓝 t, I.ext.fnDefined f [v] := by
  have h1 := hD.mono fun _ h => h.1.1
  have h2 := hi.inner (hD.mono fun _ h => h.2) hd
  have h3 := h2.fun_inv (inv_ne_zero hD.self_of_nhds.1.2)
  simp only [inv_inv] at h3
  have h4 := rd.at h1 h3
  exact ⟨h4.1, h4.2, h1⟩

end OSR.Toolkit
