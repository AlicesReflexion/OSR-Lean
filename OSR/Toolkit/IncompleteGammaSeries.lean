module

public import OSR.Toolkit.HypergeometricIntegrals
public import OSR.Toolkit.IncompleteGamma
public import OSR.Heads.IncompleteGamma
public import OSR.Heads.Gamma
public import OSR.Heads.ExpIntegralE
public import OSR.FractionalPower.Functions
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# The upper incomplete gamma function as a series

`Γ(a, z) = Γ(a) - zᵃ/a ₁F₁(a; a + 1; -z)` for `a` not in `0, -1, …`, and
`Γ(0, z) = -γ - log z + z ₂F₂(1, 1; 2, 2; -z)` (DLMF 8.7.3 and 6.6.2).  The two sides have one
derivative; the constant is found from the integral of the derivative over `(0, ∞)`, which is
`Γ(a)`, or `-γ = ∫ log t e⁻ᵗ dt`.
-/

namespace OSR.Toolkit

open Set Filter Topology MeasureTheory Complex

/-- The integral of a derivative over `(0, ∞)`, from the limits at both ends. -/
theorem integral_Ioi_of_limits {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' : ℝ → E} {l m : E} (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hi : IntegrableOn f' (Ioi 0)) (h0 : Tendsto f (𝓝[>] 0) (𝓝 l)) (hm : Tendsto f atTop (𝓝 m)) :
    ∫ t in Ioi (0 : ℝ), f' t = m - l := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := Function.update f 0 l) (f' := f') (a := 0)
    (m := m) (by rw [continuousWithinAt_update_same, Ici_sdiff_left]; exact h0)
    (fun t ht => (hd t ht).congr_of_eventuallyEq <| by
      filter_upwards [eventually_ne_nhds (ne_of_gt (mem_Ioi.1 ht))] with y hy
      exact Function.update_of_ne hy _ _) hi
    (hm.congr' <| by
      filter_upwards [eventually_ne_atTop 0] with y hy
      exact (Function.update_of_ne hy _ _).symm)
  simpa using h

theorem ofReal_mem_gammaDomain (a : ℂ) {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ GammaDomain a :=
  .inl (.inl (by simpa using ht))

theorem hasDerivAt_incompleteGamma_ofReal (a : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => complexIncompleteGamma a t) (-(gammaIntegrand a t)) t :=
  (hasDerivAt_complexIncompleteGamma (ofReal_mem_gammaDomain a ht)).comp_ofReal

theorem continuousOn_gammaIntegrand (a : ℂ) :
    ContinuousOn (fun t : ℝ => gammaIntegrand a t) (Ioi 0) := fun t ht => by
  have h0 : (t : ℂ) ∈ slitPlane := .inl (by simpa using ht)
  have : ContinuousAt (gammaIntegrand a) (t : ℂ) :=
    (continuousAt_cpow_const h0).mul (by fun_prop)
  exact (this.comp continuous_ofReal.continuousAt).continuousWithinAt

/-- `Γ(a, t) → 0` as `t → ∞`. -/
theorem tendsto_incompleteGamma_atTop (a : ℂ) :
    Tendsto (fun t : ℝ => complexIncompleteGamma a t) atTop (𝓝 0) := by
  have h1 : complexIncompleteGamma a (1 : ℝ) = gammaTail a := by
    simp [complexIncompleteGamma, OSR.ThirdParty.LeanDLMF.primitive]
  have h2 := (intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_gammaIntegrand a)
    tendsto_id).const_sub (gammaTail a)
  rw [← gammaTail, sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hs : uIcc 1 t ⊆ Ioi 0 := by
    rw [uIcc_of_le ht]; exact fun s hs => zero_lt_one.trans_le hs.1
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs' => (hasDerivAt_incompleteGamma_ofReal a (hs hs')).neg)
    (((continuousOn_gammaIntegrand a).mono hs).neg.neg.intervalIntegrable)
  simp only [neg_neg] at h3
  simp only [id, Pi.neg_apply] at h3 ⊢
  rw [h3, h1]
  ring

/-- Two functions with one derivative on the slit plane differ by a constant. -/
theorem slitPlane_const {f g f' : ℂ → ℂ} (hf : ∀ z ∈ slitPlane, HasDerivAt f (f' z) z)
    (hg : ∀ z ∈ slitPlane, HasDerivAt g (f' z) z) {z : ℂ} (hz : z ∈ slitPlane) :
    f z = g z + (f 1 - g 1) := by
  have h := isOpen_slitPlane.is_const_of_deriv_eq_zero (𝕜 := ℂ) (f := fun z => f z - g z)
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    (fun z hz => ((hf z hz).fun_sub (hg z hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => by simpa using ((hf z hz).fun_sub (hg z hz)).deriv) hz one_mem_slitPlane
  linear_combination h

theorem continuous_hypergeometricPFQ {a b : Multiset ℂ} (h : a.card ≤ b.card) :
    Continuous (hypergeometricPFQ a b) :=
  continuous_iff_continuousAt.2 fun z =>
    ((hasDerivAt_regularizedHGFun h z).const_mul _).continuousAt

/-- `Γ(0, z) = -γ - log z + z ₂F₂(1, 1; 2, 2; -z)`. -/
theorem complexIncompleteGamma_zero {z : ℂ} (hz : z ∈ slitPlane) :
    complexIncompleteGamma 0 z = -Real.eulerMascheroniConstant - log z +
      z * hypergeometricPFQ {1, 1} {2, 2} (-z) := by
  set G := hypergeometricPFQ {1, 1} {2, 2}
  have hS : ∀ z, HasDerivAt (fun z => z * G (-z)) (hypergeometricPFQ {1} {2} (-z)) z := fun z => by
    have := hypergeometricPFQ_laws.linear (a := {1}) (b := {2}) (by simp) (-1) z
    simpa [G] using this
  have key : ∀ {z : ℂ}, z ∈ slitPlane → complexIncompleteGamma 0 z = (-log z + z * G (-z)) +
      (complexIncompleteGamma 0 1 - (-log 1 + 1 * G (-1))) := fun hz =>
    slitPlane_const (f' := fun z => -(z ^ ((0 : ℂ) - 1) * exp (-z)))
      (fun z hz => hasDerivAt_complexIncompleteGamma (.inl hz))
      (fun z hz => ((hasDerivAt_log hz).fun_neg.fun_add (hS z)).congr_deriv <| by
        have h1 := hypergeometricPFQ_laws.mul_one_two Complex.hasDerivAt_exp exp_zero (-z)
        have h0 := slitPlane_ne_zero hz
        rw [zero_sub, cpow_neg_one]
        field_simp
        linear_combination -h1) hz
  set C := complexIncompleteGamma 0 1 - (-log 1 + 1 * G (-1))
  suffices hC : C = -Real.eulerMascheroniConstant by rw [key hz, hC]; ring
  have hint : IntegrableOn (fun t : ℝ => ((Real.log t * Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
    refine Integrable.ofReal ?_
    by_contra hn
    have h1 := Real.eulerMascheroniConstant_eq_neg_integral_log
    have h2 : ∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t) = 0 := integral_undef hn
    rw [h2] at h1
    have := Real.one_half_lt_eulerMascheroniConstant
    linarith
  have hlog : Tendsto (fun t : ℝ => ((Real.log t * (1 - Real.exp (-t)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ofReal_zero]
    refine (continuous_ofReal.tendsto 0).comp ?_
    have h1 : Tendsto (fun t : ℝ => ‖Real.log t * t‖) (𝓝[>] 0) (𝓝 0) := by
      have h2 := ((Real.continuous_mul_log.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).norm
      simp only [zero_mul, norm_zero] at h2
      exact h2.congr fun t => by rw [mul_comm]
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := Real.add_one_le_exp (-t)
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht.le]
    linarith
  have hG : Tendsto (fun t : ℝ => (t : ℂ) * G (-t)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => (t : ℂ) * G (-t) :=
      continuous_ofReal.mul ((continuous_hypergeometricPFQ (by simp)).comp continuous_ofReal.neg)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := integral_Ioi_of_limits
    (f := fun t : ℝ => -((Real.log t * Real.exp (-t) : ℝ) : ℂ) - complexIncompleteGamma 0 t)
    (f' := fun t : ℝ => ((Real.log t * Real.exp (-t) : ℝ) : ℂ)) (l := -C) (m := 0) (fun t ht => ?_)
    hint ?_ ?_
  · have h2 := integral_complex_ofReal (f := fun t : ℝ => Real.log t * Real.exp (-t))
      (μ := volume.restrict (Ioi 0))
    rw [h2, zero_sub, neg_neg] at h
    rw [← h, Real.eulerMascheroniConstant_eq_neg_integral_log]
    push_cast
    ring
  · have ht0 : t ≠ 0 := ne_of_gt ht
    have h1 := ((Real.hasDerivAt_log ht0).fun_mul (Real.hasDerivAt_exp (-t) |>.comp t
      (hasDerivAt_neg t))).ofReal_comp
    refine (h1.fun_neg.fun_sub (hasDerivAt_incompleteGamma_ofReal 0 ht)).congr_deriv ?_
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    simp only [Function.comp, gammaIntegrand, zero_sub, cpow_neg_one]
    push_cast
    field_simp
    ring
  · have h1 := (hlog.sub hG).sub_const C
    simp only [sub_zero, zero_sub] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [key (.inl (by simpa using ht)), ← ofReal_log ht.le]
    push_cast
    ring
  · have h1 : Tendsto (fun t : ℝ => ((Real.log t * Real.exp (-t) : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [← ofReal_zero]
      refine (continuous_ofReal.tendsto 0).comp ?_
      have h2 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [eventually_ge_atTop 1] with t ht
        exact mul_nonneg (Real.log_nonneg ht) (Real.exp_pos _).le
      · filter_upwards [eventually_gt_atTop 0] with t ht
        exact mul_le_mul_of_nonneg_right
          ((Real.log_le_sub_one_of_pos ht).trans (by linarith)) (Real.exp_pos _).le
    simpa using h1.neg.sub (tendsto_incompleteGamma_atTop 0)

/-- `Γ(a, z) = Γ(a) - zᵃ/a ₁F₁(a; a + 1; -z)` for `Re a > 0`. -/
theorem complexIncompleteGamma_eq_of_re_pos {a z : ℂ} (ha : 0 < a.re) (hz : z ∈ slitPlane) :
    complexIncompleteGamma a z =
      Gamma a - z ^ a / a * hypergeometricPFQ {a} {a + 1} (-z) := by
  have ha' : ∀ m : ℕ, a ≠ -m := fun m h => by
    rw [h] at ha
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    simp at ha
    linarith
  have ha0 : a ≠ 0 := by simpa using ha' 0
  set M := hypergeometricPFQ {a} {a + 1}
  have key : ∀ {z : ℂ}, z ∈ slitPlane → complexIncompleteGamma a z = -(z ^ a / a * M (-z)) +
      (complexIncompleteGamma a 1 - -(1 ^ a / a * M (-1))) := fun hz =>
    slitPlane_const (f' := fun z => -(z ^ (a - 1) * exp (-z)))
      (fun z hz => hasDerivAt_complexIncompleteGamma (.inl hz))
      (fun z hz => by
        obtain ⟨d, h1, h2⟩ := hypergeometricPFQ_laws.step (a := 0) (b := 0) le_rfl ha' (-z)
        rw [hypergeometricPFQ_laws.exp] at h2
        have h3 := (((hasDerivAt_id' z).cpow_const (c := a) hz).div_const a).fun_mul
          (h1.comp z (hasDerivAt_neg z))
        refine h3.fun_neg.congr_deriv ?_
        have e : z ^ a = z ^ (a - 1) * z := by
          conv_lhs => rw [← sub_add_cancel a 1, cpow_add _ _ (slitPlane_ne_zero hz), cpow_one]
        simp only [Function.comp, e]
        field_simp
        linear_combination (-z ^ (a - 1)) * h2) hz
  set C := complexIncompleteGamma a 1 - -(1 ^ a / a * M (-1))
  suffices hC : C = Gamma a by rw [key hz, hC]; ring
  have hM : Tendsto (fun t : ℝ => (t : ℂ) ^ a / a * M (-t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun t : ℝ => M (-t) :=
      (continuous_hypergeometricPFQ (by simp)).comp continuous_ofReal.neg
    have h2 := (continuousAt_ofReal_cpow_const 0 a (.inl ha)).tendsto.div_const a |>.mul
      (h1.tendsto 0)
    simpa [zero_cpow ha0] using h2.mono_left nhdsWithin_le_nhds
  have h := integral_Ioi_of_limits (f := fun t : ℝ => -complexIncompleteGamma a t)
    (f' := fun t : ℝ => gammaIntegrand a t) (l := -C) (m := 0)
    (fun t ht => by simpa using (hasDerivAt_incompleteGamma_ofReal a ht).fun_neg)
    ((GammaIntegral_convergent ha).congr_fun (fun t _ => by
      simp only [gammaIntegrand]; push_cast; ring) measurableSet_Ioi) ?_
    (by simpa using (tendsto_incompleteGamma_atTop a).neg)
  · rw [Gamma_eq_integral ha, GammaIntegral]
    rw [zero_sub, neg_neg] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp only [gammaIntegrand]; push_cast; ring
  · have h1 := hM.sub_const C
    rw [zero_sub] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [key (.inl (by simpa using ht))]
    ring

/-- `Γ(a, z) = Γ(a) - zᵃ/a ₁F₁(a; a + 1; -z)`. -/
theorem complexIncompleteGamma_eq {a z : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (hz : z ∈ slitPlane) :
    complexIncompleteGamma a z =
      Gamma a - z ^ a / a * hypergeometricPFQ {a} {a + 1} (-z) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  induction n generalizing a with
  | zero => exact complexIncompleteGamma_eq_of_re_pos (by simpa using hn) hz
  | succ n ih =>
    have ha' := ne_neg_natCast_add_one ha
    have h := ih ha' (by push_cast at hn; simp; linarith)
    have h0 : a ≠ 0 := by simpa using ha 0
    have h1 : a + 1 ≠ 0 := by simpa using ha' 0
    rw [complexIncompleteGamma_add_one (.inl hz), Gamma_add_one _ h0,
      cpow_add _ _ (slitPlane_ne_zero hz), cpow_one] at h
    rw [hypergeometricPFQ_laws.shift ha (-z)]
    refine mul_left_cancel₀ h0 ?_
    rw [eq_sub_of_add_eq h]
    field_simp
    ring

/-! ### Over ℝ -/

theorem realIncompleteGamma_zero {x : ℝ} (hx : 0 < x) :
    realIncompleteGamma 0 x = -Real.eulerMascheroniConstant - Real.log x +
      x * realHypergeometricPFQ {1, 1} {2, 2} (-x) := by
  have h := complexIncompleteGamma_zero (z := x) (.inl (by simpa using hx))
  have h1 := complexIncompleteGamma_ofReal (a := 0) (x := x) (.inl hx)
  have h2 := hypergeometricPFQ_ofReal (a := {1, 1}) (b := {2, 2}) (by simp) (-x)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, ofReal_one,
    ofReal_ofNat, ofReal_neg, ofReal_zero] at h h1 h2
  rw [h1, h2, ← ofReal_log hx.le] at h
  exact_mod_cast h

theorem realIncompleteGamma_eq {a x : ℝ} (ha : ∀ m : ℕ, a ≠ -m) (hx : 0 < x) :
    realIncompleteGamma a x =
      Real.Gamma a - x ^ a / a * realHypergeometricPFQ {a} {a + 1} (-x) := by
  have h := complexIncompleteGamma_eq (a := a) (z := x) (fun m => by exact_mod_cast ha m)
    (.inl (by simpa using hx))
  have h1 := complexIncompleteGamma_ofReal (a := a) (x := x) (.inl hx)
  have h2 := hypergeometricPFQ_ofReal (a := {a}) (b := {a + 1}) (by simp) (-x)
  simp only [Multiset.map_singleton, ofReal_one, ofReal_add, ofReal_neg] at h2
  rw [h1, h2, Gamma_ofReal, ← ofReal_cpow hx.le] at h
  exact_mod_cast h

/-! ### In an interpretation -/

open OSR OSR.FractionalPower OSR.Calculus

/-- `Γ`, with the values `g a` of the gamma function and the constant `γ`, has the series above
on `D`. -/
structure GammaSeries {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I)
    (F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜) (Γ : 𝕜 → 𝕜 → 𝕜) (g : 𝕜 → 𝕜) (γ : 𝕜) (D : Set 𝕜) :
    Prop extends LogDomain I D where
  zero : ∀ z ∈ D, Γ 0 z = -γ - I.ln z + z * F {1, 1} {2, 2} (-z)
  eq : ∀ a : 𝕜, (∀ m : ℕ, a ≠ -m) → ∀ z ∈ D, Γ a z = g a - P.pow z a / a * F {a} {a + 1} (-z)
  pow : ∀ a, ∀ z ∈ D, P.powDefined z a
  pow_neg : ∀ a, ∀ z ∈ D, P.pow z a ≠ 0 ∧ P.pow z (-a) = (P.pow z a)⁻¹

theorem GammaSeries.real (E : Ext ℝ) : GammaSeries (Interp.real.withExt E) (.realWith E)
    realHypergeometricPFQ realIncompleteGamma Real.Gamma Real.eulerMascheroniConstant (Ioi 0) where
  toLogDomain := .real E
  zero _ h := realIncompleteGamma_zero h
  eq _ ha _ h := realIncompleteGamma_eq ha h
  pow _ _ h := .inl h
  pow_neg _ _ h := ⟨(Real.rpow_pos_of_pos h _).ne', Real.rpow_neg (le_of_lt h) _⟩

theorem GammaSeries.complex (E : Ext ℂ) : GammaSeries (Interp.complex.withExt E) (.complexWith E)
    hypergeometricPFQ complexIncompleteGamma Complex.Gamma Real.eulerMascheroniConstant
      slitPlane where
  toLogDomain := .complex E
  zero _ h := complexIncompleteGamma_zero h
  eq _ ha _ h := complexIncompleteGamma_eq ha h
  pow _ _ h := .inl h
  pow_neg _ _ h := ⟨by simp [Interp.withExt, PowerExt.complexWith, PowerExt.complex,
    cpow_eq_zero_iff, slitPlane_ne_zero h], cpow_neg _ _⟩

/-- For `a` not in `1, 2, …` the domain of `Γ(a, ·)` is that of the logarithm. -/
theorem realGammaDomain_iff {a x : ℝ} (ha : ∀ n : ℕ, a ≠ n + 1) : x ∈ RealGammaDomain a ↔ 0 < x :=
  or_iff_left fun ⟨n, hn⟩ => ha n hn

theorem gammaDomain_iff {a z : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1) : z ∈ GammaDomain a ↔ z ∈ slitPlane :=
  or_iff_left fun ⟨n, hn⟩ => ha n hn

/-- `(d x)^s ₂F₂(s, s; s + 1, s + 1; -b x)`: one pair of parameters goes. -/
theorem pow_mul_pfq {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {e : 𝕜 → 𝕜} (K : PowerCalc I P) (L : PFQLaws F e)
    {b d s t : 𝕜} (hs : ∀ m : ℕ, s ≠ -m) (hp : P.powDefined (d * t) s) :
    HasDerivAt (fun v => P.pow (d * v) s * F {s, s} {s + 1, s + 1} (-(b * v)))
      (P.pow (d * t) s * (s * F {s} {s + 1} (-(b * t))) * t⁻¹) t := by
  obtain ⟨D, h1, h2⟩ := L.step (a := {s}) (b := {s + 1}) (by simp) hs (-(b * t))
  have h0 := K.ne_zero _ _ hp
  have hd := left_ne_zero_of_mul h0
  have ht := right_ne_zero_of_mul h0
  refine ((K.hasDerivAt_comp' hp ((hasDerivAt_id' t).const_mul d)).fun_mul
    (h1.comp t ((hasDerivAt_id' t).const_mul b).fun_neg)).congr_deriv ?_
  simp only [Function.comp, Multiset.insert_eq_cons] at h2 ⊢
  generalize F (s ::ₘ {s}) ((s + 1) ::ₘ {s + 1}) (-(b * t)) = A at h2 ⊢
  generalize F {s} {s + 1} (-(b * t)) = B at h2 ⊢
  field_simp
  linear_combination P.pow (d * t) s * h2

/-- What `Not[IntegerQ[a]]` gives. -/
theorem ne_intCast_of_nint {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {a : 𝕜}
    (h : ∀ k : ℤ, ¬I.toInt? a = some k) (k : ℤ) : a ≠ k := fun hk => h k ((I.toInt?_eq _ _).2 hk)

end OSR.Toolkit
