module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.WithExt
public import OSR.Heads.ProductLog
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Rubi section 8.9: lemmas (core v2 layout, docs/core-v2.md)

One proof serves both domains: `ProductLogCalc I W D` collects what the proofs use about the
product logarithm of an interpretation, and `ProductLogCalc.real` and `ProductLogCalc.complex`
establish it.  The rules of the section have the argument `a + b x` or `a x^n`;
`hasDerivAt_affine_mul_pow` and `hasDerivAt_pow_monomial` are the derivatives their proofs need. -/

namespace OSR.Rubi.S8_9

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `I` reads `ProductLog` as `W`, defined on the open set `D`. -/
structure ProductLogCalc (I : Interp 𝕜) (W : 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  head : ∀ z, I.ext.head ⟨"rubi1", "ProductLog"⟩ [z] = W z
  dom : ∀ z, I.ext.headDefined ⟨"rubi1", "ProductLog"⟩ [z] ↔ z ∈ D
  one_add_ne : ∀ z ∈ D, 1 + W z ≠ 0
  /-- `W' z = 1 / (e^W (1 + W))`, with the exponential written as `z / W`. -/
  arg_ne : ∀ z ∈ D, W z ≠ 0 → z ≠ 0
  ne_zero : ∀ z ∈ D, z ≠ 0 → W z ≠ 0
  mul_exp : ∀ z ∈ D, W z * I.exp (W z) = z
  deriv : ∀ z ∈ D, W z ≠ 0 → HasDerivAt W (W z / (z * (1 + W z))) z

theorem ProductLogCalc.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.productLog]) :
    ProductLogCalc (Interp.real.withExt E) Heads.realProductLog {x | -Real.exp (-1) < x} := by
  have h := hE Heads.productLog (by simp) _ rfl
  simp only [Ext.Gives, Heads.productLog] at h
  have hne : ∀ z, -Real.exp (-1) < z → Heads.realProductLog z ≠ 0 → z ≠ 0 := fun z hz hw => by
    rw [← Heads.realProductLog_mul_exp hz]
    exact mul_ne_zero hw (Real.exp_pos _).ne'
  refine ⟨fun z => (h [z]).1, fun z => (h [z]).2, fun z hz => ?_, hne, fun z hz hz0 hw => ?_,
    fun z hz => Heads.realProductLog_mul_exp hz, fun z hz hw => ?_⟩
  · have := Heads.neg_one_lt_realProductLog hz
    linarith
  · exact hz0 (by rw [← Heads.realProductLog_mul_exp hz, hw, zero_mul])
  · refine (Heads.hasDerivAt_realProductLog hz).congr_deriv ?_
    have := Heads.neg_one_lt_realProductLog hz
    have h1 : 1 + Heads.realProductLog z ≠ 0 := by linarith
    have hz0 := hne z hz hw
    have he := (Real.exp_pos (Heads.realProductLog z)).ne'
    field_simp
    linarith [Heads.realProductLog_mul_exp hz]

theorem ProductLogCalc.complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.productLog]) :
    ProductLogCalc (Interp.complex.withExt E) Heads.complexProductLog Heads.productLogPlane := by
  have h := hE Heads.productLog (by simp) _ rfl
  simp only [Ext.Gives, Heads.productLog] at h
  have hne : ∀ z, Heads.complexProductLog z ≠ 0 → z ≠ 0 := fun z hw => by
    rw [← Heads.complexProductLog_mul_exp z]
    exact mul_ne_zero hw (Complex.exp_ne_zero _)
  refine ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => Heads.one_add_complexProductLog_ne_zero hz, fun z _ => hne z,
    fun z _ hz0 hw => hz0 (by rw [← Heads.complexProductLog_mul_exp z, hw, zero_mul]),
    fun z _ => Heads.complexProductLog_mul_exp z, fun z hz hw => ?_⟩
  refine (Heads.hasDerivAt_complexProductLog hz).congr_deriv ?_
  have h1 := Heads.one_add_complexProductLog_ne_zero hz
  have hz0 := hne z hw
  have he := Complex.exp_ne_zero (Heads.complexProductLog z)
  field_simp
  linear_combination -Heads.complexProductLog_mul_exp z

namespace ProductLogCalc

variable {I : Interp 𝕜} {P : PowerExt I} {W : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The derivative of `(c W(f v))^q`, in terms of `f' / f`. -/
theorem hasDerivAt_pow (wc : ProductLogCalc I W D) (K : PowerCalc I P) {f : 𝕜 → 𝕜}
    {f' c q t : 𝕜} (hD : f t ∈ D) (hq : P.powDefined (c * W (f t)) q) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun v => P.pow (c * W (f v)) q)
      (q * P.pow (c * W (f t)) q * f' / (f t * (1 + W (f t)))) t := by
  have hcW := K.ne_zero _ _ hq
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have h1 := wc.one_add_ne _ hD
  have h0 := wc.arg_ne _ hD hW
  have hw := (wc.deriv _ hD hW).comp t hf
  refine (K.hasDerivAt_comp' (f := fun v => c * W (f v)) hq (hw.const_mul c)).congr_deriv ?_
  field_simp

/-- The derivative of `(a + b v) (c W(a + b v))^q`. -/
theorem hasDerivAt_affine_mul_pow (wc : ProductLogCalc I W D) (K : PowerCalc I P) {a b c q t : 𝕜}
    (hD : a + b * t ∈ D) (hq : P.powDefined (c * W (a + b * t)) q) :
    HasDerivAt (fun v => (a + b * v) * P.pow (c * W (a + b * v)) q)
      (b * P.pow (c * W (a + b * t)) q * (1 + q / (1 + W (a + b * t)))) t := by
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have h1 := wc.one_add_ne _ hD
  have h0 := wc.arg_ne _ hD (right_ne_zero_of_mul (K.ne_zero _ _ hq))
  refine (hf.fun_mul (wc.hasDerivAt_pow K hD hq hf)).congr_deriv ?_
  field_simp

/-- The derivative of `(c W(a v^n))^q`. -/
theorem hasDerivAt_pow_monomial (wc : ProductLogCalc I W D) (K : PowerCalc I P) {a c n q t : 𝕜}
    (hn : P.powDefined t n) (hD : a * P.pow t n ∈ D)
    (hq : P.powDefined (c * W (a * P.pow t n)) q) :
    HasDerivAt (fun v => P.pow (c * W (a * P.pow v n)) q)
      (q * n * P.pow (c * W (a * P.pow t n)) q / (t * (1 + W (a * P.pow t n)))) t := by
  have ht := K.ne_zero _ _ hn
  have h1 := wc.one_add_ne _ hD
  have h0 := wc.arg_ne _ hD (right_ne_zero_of_mul (K.ne_zero _ _ hq))
  have ha := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  refine (wc.hasDerivAt_pow (f := fun v => a * P.pow v n) K hD hq
    ((K.hasDerivAt_var hn).const_mul a)).congr_deriv ?_
  field_simp

/-- The derivative of `v (c W(a v^n))^q`. -/
theorem hasDerivAt_mul_pow_monomial (wc : ProductLogCalc I W D) (K : PowerCalc I P)
    {a c n q t : 𝕜} (hn : P.powDefined t n) (hD : a * P.pow t n ∈ D)
    (hq : P.powDefined (c * W (a * P.pow t n)) q) :
    HasDerivAt (fun v => v * P.pow (c * W (a * P.pow v n)) q)
      (P.pow (c * W (a * P.pow t n)) q * (1 + q * n / (1 + W (a * P.pow t n)))) t := by
  have ht := K.ne_zero _ _ hn
  have h1 := wc.one_add_ne _ hD
  refine ((hasDerivAt_id' t).fun_mul (wc.hasDerivAt_pow_monomial K hn hD hq)).congr_deriv ?_
  field_simp

/-- The derivative of `v^(m + 1) (c W(a v^n))^q`. -/
theorem hasDerivAt_pow_mul_pow_monomial (wc : ProductLogCalc I W D) (K : PowerCalc I P)
    {a c m n q t : 𝕜} (hm : P.powDefined t m) (hn : P.powDefined t n) (hD : a * P.pow t n ∈ D)
    (hq : P.powDefined (c * W (a * P.pow t n)) q) :
    HasDerivAt (fun v => P.pow v (m + 1) * P.pow (c * W (a * P.pow v n)) q)
      (P.pow t m * P.pow (c * W (a * P.pow t n)) q *
        (m + 1 + q * n / (1 + W (a * P.pow t n)))) t := by
  have ht := K.ne_zero _ _ hn
  have h1 := wc.one_add_ne _ hD
  refine ((K.hasDerivAt_var (K.defined_add_one hm)).fun_mul
    (wc.hasDerivAt_pow_monomial K hn hD hq)).congr_deriv ?_
  rw [K.pow_add_one m ht]
  field_simp

end ProductLogCalc

/-! ### Witnesses for the counterexamples -/

theorem exp_one_mem_real : Real.exp 1 ∈ {x : ℝ | -Real.exp (-1) < x} := by
  have h1 := Real.exp_pos 1
  have h2 := Real.exp_pos (-1)
  simp only [Set.mem_ofPred_eq]
  linarith

theorem realProductLog_exp_one : Heads.realProductLog (Real.exp 1) = 1 := by
  simpa using Heads.realProductLog_eq (y := 1) (by norm_num)

theorem exp_one_mem_complex : ((Real.exp 1 : ℝ) : ℂ) ∈ Heads.productLogPlane :=
  Or.inl (by rw [Complex.ofReal_re]; exact exp_one_mem_real)

theorem complexProductLog_exp_one : Heads.complexProductLog (Real.exp 1 : ℝ) = 1 := by
  rw [Heads.complexProductLog_ofReal exp_one_mem_real, realProductLog_exp_one, Complex.ofReal_one]

theorem zero_mem_real : (0 : ℝ) ∈ {x : ℝ | -Real.exp (-1) < x} :=
  neg_lt_zero.2 (Real.exp_pos (-1))

theorem realProductLog_zero : Heads.realProductLog 0 = 0 := by
  simpa using Heads.realProductLog_eq (y := 0) (by norm_num)

theorem zero_mem_complex : (0 : ℂ) ∈ Heads.productLogPlane :=
  Or.inl (by simpa using Real.exp_pos (-1))

theorem complexProductLog_zero : Heads.complexProductLog 0 = 0 := by
  have h := Heads.complexProductLog_mul_exp 0
  exact (mul_eq_zero.1 h).resolve_right (Complex.exp_ne_zero _)

theorem ordCalc_realWith (E : Ext ℝ) : OrdCalc (Interp.real.withExt E) :=
  ⟨OrdCalc.real.ne, OrdCalc.real.trans⟩

theorem ordCalc_complexWith (E : Ext ℂ) : OrdCalc (Interp.complex.withExt E) :=
  ⟨OrdCalc.complex.ne, OrdCalc.complex.trans⟩

theorem supported_real : Supported HeadSem.real [Heads.productLog] := by
  simp [Supported, Heads.productLog]

theorem supported_complex : Supported HeadSem.complex [Heads.productLog] := by
  simp [Supported, Heads.productLog]

end OSR.Rubi.S8_9
