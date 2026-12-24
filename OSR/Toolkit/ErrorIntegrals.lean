module
public import OSR.Toolkit.ErrorFunctions
public import OSR.Toolkit.SubstitutionRule
public import OSR.Heads.Erfc
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SignCalc
public import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section

/-! # Laws of the error functions and the Fresnel integrals, for both domains

A rule's proof uses these laws, the power laws (`PowerCalc`), and the elementary functions
(`FunCalc`) in any interpretation; the statements over ℝ and over ℂ are its instances. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `I` reads the head `s` as an entire function `G` with `G' = g`. -/
structure EntireHead (I : Interp 𝕜) (s : OMSymbol) (G g : 𝕜 → 𝕜) : Prop where
  head : ∀ z, I.ext.head s [z] = G z
  dom : ∀ z, I.ext.headDefined s [z]
  deriv : ∀ z, HasDerivAt G (g z) z

theorem EntireHead.comp {s : OMSymbol} {G g u : 𝕜 → 𝕜} {u' t : 𝕜} (H : EntireHead I s G g)
    (hu : HasDerivAt u u' t) : HasDerivAt (fun v => G (u v)) (g (u t) * u') t :=
  (H.deriv (u t)).comp t hu

/-- `Erf`, with `Erf' z = 2/√π e^(-z²)`. -/
abbrev IsErf (I : Interp 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  EntireHead I ⟨"rubi1", "Erf"⟩ G fun z => 2 * (I.root I.pi 2)⁻¹ * (I.exp (z ^ 2))⁻¹
/-- `Erfc = 1 - Erf`. -/
abbrev IsErfc (I : Interp 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  EntireHead I ⟨"rubi1", "Erfc"⟩ G fun z => -(2 * (I.root I.pi 2)⁻¹ * (I.exp (z ^ 2))⁻¹)
/-- `Erfi`, with `Erfi' z = 2/√π e^(z²)`. -/
abbrev IsErfi (I : Interp 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  EntireHead I ⟨"rubi1", "Erfi"⟩ G fun z => 2 * (I.root I.pi 2)⁻¹ * I.exp (z ^ 2)
/-- `FresnelS`, with `FresnelS' z = sin (π z²/2)`. -/
abbrev IsFresnelS (I : Interp 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  EntireHead I ⟨"rubi1", "FresnelS"⟩ G fun z => I.sin (I.pi * 2⁻¹ * z ^ 2)
/-- `FresnelC`, with `FresnelC' z = cos (π z²/2)`. -/
abbrev IsFresnelC (I : Interp 𝕜) (G : 𝕜 → 𝕜) : Prop :=
  EntireHead I ⟨"rubi1", "FresnelC"⟩ G fun z => I.cos (I.pi * 2⁻¹ * z ^ 2)

theorem mul_half_comm (a b : 𝕜) : a * b / 2 = a * 2⁻¹ * b := by ring

theorem two_div_mul_exp {r a b : 𝕜} (h : b = a⁻¹) : 2 / r * b = 2 * r⁻¹ * a⁻¹ := by
  rw [h, div_eq_mul_inv]

section

variable {l : List HeadSem}

theorem IsErf.real {E : Ext ℝ} (hl : Heads.erf ∈ l) (hE : E.Admits HeadSem.real l) :
    IsErf (Interp.real.withExt E) Heads.realErf := by
  have h := hE Heads.erf hl _ rfl
  simp only [Ext.Gives, Heads.erf] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    ((ErfCalc.real E).erf_deriv z).congr_deriv (two_div_mul_exp (Real.exp_neg _))⟩

theorem IsErf.complex {E : Ext ℂ} (hl : Heads.erf ∈ l) (hE : E.Admits HeadSem.complex l) :
    IsErf (Interp.complex.withExt E) Heads.complexErf := by
  have h := hE Heads.erf hl _ rfl
  simp only [Ext.Gives, Heads.erf] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    ((ErfCalc.complex E).erf_deriv z).congr_deriv (two_div_mul_exp (Complex.exp_neg _))⟩

theorem IsErfc.real {E : Ext ℝ} (hl : Heads.erfc ∈ l) (hE : E.Admits HeadSem.real l) :
    IsErfc (Interp.real.withExt E) Heads.realErfc := by
  have h := hE Heads.erfc hl _ rfl
  simp only [Ext.Gives, Heads.erfc] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (((ErfCalc.real E).erf_deriv z).const_sub 1).congr_deriv
      (congrArg Neg.neg (two_div_mul_exp (Real.exp_neg _)))⟩

theorem IsErfc.complex {E : Ext ℂ} (hl : Heads.erfc ∈ l) (hE : E.Admits HeadSem.complex l) :
    IsErfc (Interp.complex.withExt E) Heads.complexErfc := by
  have h := hE Heads.erfc hl _ rfl
  simp only [Ext.Gives, Heads.erfc] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (((ErfCalc.complex E).erf_deriv z).const_sub 1).congr_deriv
      (congrArg Neg.neg (two_div_mul_exp (Complex.exp_neg _)))⟩

theorem IsErfi.real {E : Ext ℝ} (hl : Heads.erfi ∈ l) (hE : E.Admits HeadSem.real l) :
    IsErfi (Interp.real.withExt E) Heads.realErfi := by
  have h := hE Heads.erfi hl _ rfl
  simp only [Ext.Gives, Heads.erfi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    ((ErfCalc.real E).erfi_deriv z).congr_deriv (by rw [div_eq_mul_inv])⟩

theorem IsErfi.complex {E : Ext ℂ} (hl : Heads.erfi ∈ l) (hE : E.Admits HeadSem.complex l) :
    IsErfi (Interp.complex.withExt E) Heads.complexErfi := by
  have h := hE Heads.erfi hl _ rfl
  simp only [Ext.Gives, Heads.erfi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    ((ErfCalc.complex E).erfi_deriv z).congr_deriv (by rw [div_eq_mul_inv])⟩

theorem IsFresnelS.real {E : Ext ℝ} (hl : Heads.fresnelS ∈ l) (hE : E.Admits HeadSem.real l) :
    IsFresnelS (Interp.real.withExt E) Heads.realFresnelS := by
  have h := hE Heads.fresnelS hl _ rfl
  simp only [Ext.Gives, Heads.fresnelS] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (Heads.hasDerivAt_realFresnelS z).congr_deriv (congrArg Real.sin (mul_half_comm _ _))⟩

theorem IsFresnelS.complex {E : Ext ℂ} (hl : Heads.fresnelS ∈ l)
    (hE : E.Admits HeadSem.complex l) :
    IsFresnelS (Interp.complex.withExt E) Heads.complexFresnelS := by
  have h := hE Heads.fresnelS hl _ rfl
  simp only [Ext.Gives, Heads.fresnelS] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (Heads.hasDerivAt_complexFresnelS z).congr_deriv (congrArg Complex.sin (mul_half_comm _ _))⟩

theorem IsFresnelC.real {E : Ext ℝ} (hl : Heads.fresnelC ∈ l) (hE : E.Admits HeadSem.real l) :
    IsFresnelC (Interp.real.withExt E) Heads.realFresnelC := by
  have h := hE Heads.fresnelC hl _ rfl
  simp only [Ext.Gives, Heads.fresnelC] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (Heads.hasDerivAt_realFresnelC z).congr_deriv (congrArg Real.cos (mul_half_comm _ _))⟩

theorem IsFresnelC.complex {E : Ext ℂ} (hl : Heads.fresnelC ∈ l)
    (hE : E.Admits HeadSem.complex l) :
    IsFresnelC (Interp.complex.withExt E) Heads.complexFresnelC := by
  have h := hE Heads.fresnelC hl _ rfl
  simp only [Ext.Gives, Heads.fresnelC] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, fun z =>
    (Heads.hasDerivAt_complexFresnelC z).congr_deriv (congrArg Complex.cos (mul_half_comm _ _))⟩

end

theorem powCalc_four (K : PowerCalc I P) (u : 𝕜) : P.pow u 4 = u ^ 4 := by
  have := K.pow_int u 4
  simpa using this

theorem imaginaryUnit_complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.imaginaryUnit ∈ l)
    (hE : E.Admits HeadSem.complex l) :
    E.head ⟨"nums1", "i"⟩ [] = Complex.I ∧ E.headDefined ⟨"nums1", "i"⟩ [] := by
  have h := hE Heads.imaginaryUnit hl _ rfl
  simp only [Ext.Gives, Heads.imaginaryUnit] at h
  exact ⟨(h []).1, (h []).2.2 rfl⟩

/-- `d² = q² b⁴` is `d = ±q b²`. -/
theorem eq_or_eq_neg_of_sq_eq {q b d : 𝕜} (h : d ^ 2 = q ^ 2 * b ^ 4) :
    d = q * b ^ 2 ∨ d = -(q * b ^ 2) :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (by ring))

/-- `S(b x)' = ε b sin (d x²)` with `ε = ±1`, for `d² = π² b⁴/4`. -/
theorem fresnelS_deriv (S : SignCalc I) [CharZero 𝕜] {G : 𝕜 → 𝕜} (hG : IsFresnelS I G)
    {b d t : 𝕜} (hd : d ^ 2 = I.pi ^ 2 * 4⁻¹ * b ^ 4) (hb : b ≠ 0) :
    ∃ ε : 𝕜, (ε = 1 ∨ ε = -1) ∧ I.pi = 2 * ε * d * (b ^ 2)⁻¹ ∧
      HasDerivAt (fun v => G (b * v)) (ε * I.sin (d * t ^ 2) * b) t := by
  rcases eq_or_eq_neg_of_sq_eq (q := I.pi * 2⁻¹) (b := b) (hd.trans (by ring)) with e | e
  · refine ⟨1, .inl rfl, by rw [e]; field_simp, (hG.comp linear_deriv).congr_deriv ?_⟩
    rw [one_mul, e, show I.pi * 2⁻¹ * b ^ 2 * t ^ 2 = I.pi * 2⁻¹ * (b * t) ^ 2 by ring]
  · refine ⟨-1, .inr rfl, by rw [e]; field_simp, (hG.comp linear_deriv).congr_deriv ?_⟩
    rw [e, show -(I.pi * 2⁻¹ * b ^ 2) * t ^ 2 = -(I.pi * 2⁻¹ * (b * t) ^ 2) by ring, S.sin_neg]
    ring

/-- `C(b x)' = b cos (d x²)`, for `d² = π² b⁴/4`; `ε = ±1` is the sign of `d/(π b²)`. -/
theorem fresnelC_deriv (S : SignCalc I) [CharZero 𝕜] {G : 𝕜 → 𝕜} (hG : IsFresnelC I G)
    {b d t : 𝕜} (hd : d ^ 2 = I.pi ^ 2 * 4⁻¹ * b ^ 4) (hb : b ≠ 0) :
    ∃ ε : 𝕜, (ε = 1 ∨ ε = -1) ∧ I.pi = 2 * ε * d * (b ^ 2)⁻¹ ∧
      HasDerivAt (fun v => G (b * v)) (I.cos (d * t ^ 2) * b) t := by
  rcases eq_or_eq_neg_of_sq_eq (q := I.pi * 2⁻¹) (b := b) (hd.trans (by ring)) with e | e
  · refine ⟨1, .inl rfl, by rw [e]; field_simp, (hG.comp linear_deriv).congr_deriv ?_⟩
    rw [e, show I.pi * 2⁻¹ * b ^ 2 * t ^ 2 = I.pi * 2⁻¹ * (b * t) ^ 2 by ring]
  · refine ⟨-1, .inr rfl, by rw [e]; field_simp, (hG.comp linear_deriv).congr_deriv ?_⟩
    rw [e, show -(I.pi * 2⁻¹ * b ^ 2) * t ^ 2 = -(I.pi * 2⁻¹ * (b * t) ^ 2) by ring, S.cos_neg]

theorem complex_sin_exp (u : ℂ) : Complex.sin u =
    Complex.I * 2⁻¹ * (Complex.exp (-(Complex.I * u)) - Complex.exp (Complex.I * u)) := by
  rw [Complex.sin, neg_mul, mul_comm u]; ring

theorem complex_cos_exp (u : ℂ) : Complex.cos u =
    2⁻¹ * (Complex.exp (-(Complex.I * u)) + Complex.exp (Complex.I * u)) := by
  rw [Complex.cos, neg_mul, mul_comm u]; ring

/-- A function on ℂ with derivative 0 and a zero vanishes. -/
theorem eq_of_deriv_eq {f g f' : ℂ → ℂ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (hg : ∀ z, HasDerivAt g (f' z) z) (h0 : f 0 = g 0) (z : ℂ) : f z = g z := by
  have h := is_const_of_deriv_eq_zero (𝕜 := ℂ) (f := fun v => f v - g v)
    (fun v => ((hf v).sub (hg v)).differentiableAt)
    (fun v => (((hf v).fun_sub (hg v)).congr_deriv (sub_self _)).deriv) z 0
  simpa [h0, sub_eq_zero] using h

section

variable (E : Ext ℂ)

/-- `e^(-(√π/2 (1 ± i) z)²) = e^(∓ iπz²/2)`, times the constants. -/
theorem erf_scaled_deriv {s : ℂ} (z : ℂ) :
    HasDerivAt (fun v => Heads.complexErf ((Interp.complex.withExt E).root
        (Interp.complex.withExt E).pi 2 * 2⁻¹ * s * v))
      (s * Complex.exp (-(Real.pi * 4⁻¹ * s ^ 2 * z ^ 2))) z := by
  have S := SignCalc.complex E
  have h := (((ErfCalc.complex E).erf_deriv _).comp z (linear_deriv
    (b := (Interp.complex.withExt E).root (Interp.complex.withExt E).pi 2 * 2⁻¹ * s) (t := z)))
  refine h.congr_deriv ?_
  have h1 := S.rootPi_ne
  rw [show -((Interp.complex.withExt E).root (Interp.complex.withExt E).pi 2 * 2⁻¹ * s * z) ^ 2 =
    -(Real.pi * 4⁻¹ * s ^ 2 * z ^ 2) by
      rw [mul_pow, mul_pow, mul_pow, S.rootPi_sq]
      change -((Real.pi : ℂ) * _ * _ * _) = _
      ring]
  field_simp
  rfl

theorem complexFresnelS_erf (z : ℂ) : Heads.complexFresnelS z =
    (1 + Complex.I) * 4⁻¹ * Heads.complexErf ((Interp.complex.withExt E).root
        (Interp.complex.withExt E).pi 2 * 2⁻¹ * (1 + Complex.I) * z) +
      (1 + -Complex.I) * 4⁻¹ * Heads.complexErf ((Interp.complex.withExt E).root
        (Interp.complex.withExt E).pi 2 * 2⁻¹ * (1 + -Complex.I) * z) := by
  refine eq_of_deriv_eq (g := fun z => _ * Heads.complexErf _ + _ * Heads.complexErf _)
    Heads.hasDerivAt_complexFresnelS (fun z => (((erf_scaled_deriv E z).const_mul _).fun_add
      ((erf_scaled_deriv E z).const_mul _)).congr_deriv ?_) ?_ z
  · have hI := Complex.I_sq
    rw [complex_sin_exp, show -((Real.pi : ℂ) * 4⁻¹ * (1 + Complex.I) ^ 2 * z ^ 2) =
        -(Complex.I * (Real.pi * z ^ 2 / 2)) by linear_combination -(Real.pi * 4⁻¹ * z ^ 2) * hI,
      show -((Real.pi : ℂ) * 4⁻¹ * (1 + -Complex.I) ^ 2 * z ^ 2) =
        Complex.I * (Real.pi * z ^ 2 / 2) by linear_combination -(Real.pi * 4⁻¹ * z ^ 2) * hI]
    generalize Complex.exp _ = x
    generalize Complex.exp _ = y
    linear_combination (x + y) * 4⁻¹ * hI
  · simp [Heads.complexFresnelS, Heads.complexErf, ThirdParty.LeanDLMF.primitive]

theorem complexFresnelC_erf (z : ℂ) : Heads.complexFresnelC z =
    (1 + -Complex.I) * 4⁻¹ * Heads.complexErf ((Interp.complex.withExt E).root
        (Interp.complex.withExt E).pi 2 * 2⁻¹ * (1 + Complex.I) * z) +
      (1 + Complex.I) * 4⁻¹ * Heads.complexErf ((Interp.complex.withExt E).root
        (Interp.complex.withExt E).pi 2 * 2⁻¹ * (1 + -Complex.I) * z) := by
  refine eq_of_deriv_eq (g := fun z => _ * Heads.complexErf _ + _ * Heads.complexErf _)
    Heads.hasDerivAt_complexFresnelC (fun z => (((erf_scaled_deriv E z).const_mul _).fun_add
      ((erf_scaled_deriv E z).const_mul _)).congr_deriv ?_) ?_ z
  · have hI := Complex.I_sq
    rw [complex_cos_exp, show -((Real.pi : ℂ) * 4⁻¹ * (1 + Complex.I) ^ 2 * z ^ 2) =
        -(Complex.I * (Real.pi * z ^ 2 / 2)) by linear_combination -(Real.pi * 4⁻¹ * z ^ 2) * hI,
      show -((Real.pi : ℂ) * 4⁻¹ * (1 + -Complex.I) ^ 2 * z ^ 2) =
        Complex.I * (Real.pi * z ^ 2 / 2) by linear_combination -(Real.pi * 4⁻¹ * z ^ 2) * hI]
    generalize Complex.exp _ = x
    generalize Complex.exp _ = y
    linear_combination -(x + y) * 4⁻¹ * hI
  · simp [Heads.complexFresnelC, Heads.complexErf, ThirdParty.LeanDLMF.primitive]

end

end OSR.Toolkit
