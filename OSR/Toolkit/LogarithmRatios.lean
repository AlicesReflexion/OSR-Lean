module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LogarithmParts
public import OSR.Toolkit.PowerWeight

@[expose] public section

/-!
# Logarithms of products and quotients of powers of `a + b x` and `c + d x`

The derivative of a product of powers is written as `f · w` with the logarithmic derivative `w`, so
that `ln f` has the derivative `w`, however `f` is written.  Also here: the substitution
`y = (a + b x)/(c + d x)`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `a + b x` has the logarithmic derivative `b/(a + b x)`. -/
theorem logDeriv_linear {a b t : 𝕜} (h : a + b * t ≠ 0) :
    HasDerivAt (fun v => a + b * v) ((a + b * t) * (b * (a + b * t)⁻¹)) t :=
  (((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (by field_simp)

/-- A power. -/
theorem logDeriv_pow (K : PowerCalc I P) {f : 𝕜 → 𝕜} {w p t : 𝕜} (h : HasDerivAt f (f t * w) t)
    (hp : P.powDefined (f t) p) :
    HasDerivAt (fun v => P.pow (f v) p) (P.pow (f t) p * (p * w)) t :=
  (deriv_pow_comp K h hp).congr_deriv (by have := K.ne_zero _ _ hp; field_simp)

/-- A product. -/
theorem logDeriv_mul {f g : 𝕜 → 𝕜} {w z t : 𝕜} (h : HasDerivAt f (f t * w) t)
    (h' : HasDerivAt g (g t * z) t) : HasDerivAt (fun v => f v * g v) (f t * g t * (w + z)) t :=
  (h.fun_mul h').congr_deriv (by ring)

/-- A constant factor. -/
theorem logDeriv_const_mul {f : 𝕜 → 𝕜} {w t : 𝕜} (c : 𝕜) (h : HasDerivAt f (f t * w) t) :
    HasDerivAt (fun v => c * f v) (c * f t * w) t :=
  (h.const_mul c).congr_deriv (by ring)

/-- A reciprocal. -/
theorem logDeriv_inv {f : 𝕜 → 𝕜} {w t : 𝕜} (h : HasDerivAt f (f t * w) t) (h0 : f t ≠ 0) :
    HasDerivAt (fun v => (f v)⁻¹) ((f t)⁻¹ * -w) t :=
  (h.fun_inv h0).congr_deriv (by field_simp)

/-- The derivative of a logarithm is the logarithmic derivative. -/
theorem deriv_ln_of_logDeriv (L : LogCalc I) {f : 𝕜 → 𝕜} {w t : 𝕜} (h : HasDerivAt f (f t * w) t)
    (hl : I.lnDefined (f t)) : HasDerivAt (fun v => I.ln (f v)) w t :=
  ((L.ln _ hl).comp t h).congr_deriv (by have := L.ln_ne _ hl; field_simp)

/-- `ln (e ((a + b x)/(c + d x)) ^ n)`. -/
theorem deriv_ln_ratio (K : PowerCalc I P) (L : LogCalc I) {a b c d e n t : 𝕜} (hu : a + b * t ≠ 0)
    (hv : c + d * t ≠ 0) (hp : P.powDefined ((a + b * t) * (c + d * t)⁻¹) n)
    (hl : I.lnDefined (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) :
    HasDerivAt (fun x => I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))
      (n * (b * (a + b * t)⁻¹ + -(d * (c + d * t)⁻¹))) t :=
  deriv_ln_of_logDeriv L (logDeriv_const_mul e (logDeriv_pow K
    (logDeriv_mul (logDeriv_linear hu) (logDeriv_inv (logDeriv_linear hv) hv)) hp)) hl

/-- `ln (e (a + b x) ^ n (c + d x) ^ m)`. -/
theorem deriv_ln_two_powers (K : PowerCalc I P) (L : LogCalc I) {a b c d e n m t : 𝕜}
    (hu : P.powDefined (a + b * t) n) (hv : P.powDefined (c + d * t) m)
    (hl : I.lnDefined (e * P.pow (a + b * t) n * P.pow (c + d * t) m)) :
    HasDerivAt (fun x => I.ln (e * P.pow (a + b * x) n * P.pow (c + d * x) m))
      (n * (b * (a + b * t)⁻¹) + m * (d * (c + d * t)⁻¹)) t :=
  deriv_ln_of_logDeriv L (logDeriv_mul (logDeriv_const_mul e
    (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ hu)) hu))
      (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ hv)) hv)) hl

/-- `ln (e (f (a + b x) ^ p (c + d x) ^ q) ^ r)`. -/
theorem deriv_ln_product (K : PowerCalc I P) (L : LogCalc I) {a b c d e f p q r t : 𝕜}
    (hu : P.powDefined (a + b * t) p) (hv : P.powDefined (c + d * t) q)
    (hr : P.powDefined (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r)
    (hl : I.lnDefined (e * P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r)) :
    HasDerivAt (fun x => I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r))
      (r * (p * (b * (a + b * t)⁻¹) + q * (d * (c + d * t)⁻¹))) t :=
  deriv_ln_of_logDeriv L (logDeriv_const_mul e (logDeriv_pow K (logDeriv_mul (logDeriv_const_mul f
    (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ hu)) hu))
      (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ hv)) hv)) hr)) hl

/-- `ln (e (a + b x) ^ n/(c + d x) ^ n)`. -/
theorem deriv_ln_quotient (K : PowerCalc I P) (A : PowerAlg I P) (L : LogCalc I) {a b c d e n t : 𝕜}
    (hu : P.powDefined (a + b * t) n) (hv : P.powDefined (c + d * t) n)
    (hl : I.lnDefined (e * P.pow (a + b * t) n * (P.pow (c + d * t) n)⁻¹)) :
    HasDerivAt (fun x => I.ln (e * P.pow (a + b * x) n * (P.pow (c + d * x) n)⁻¹))
      (n * (b * (a + b * t)⁻¹ + -(d * (c + d * t)⁻¹))) t :=
  (deriv_ln_of_logDeriv L (logDeriv_mul (logDeriv_const_mul e
    (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ hu)) hu)) (logDeriv_inv
      (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ hv)) hv) (A.ne_zero _ _ hv))) hl).congr_deriv (by ring)

/-- `b/(a + b x) - d/(c + d x)`. -/
theorem ratio_difference {a b c d t : 𝕜} (hu : a + b * t ≠ 0) (hv : c + d * t ≠ 0) :
    b * (a + b * t)⁻¹ + -(d * (c + d * t)⁻¹) =
      (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ := by
  rw [mul_inv]
  linear_combination d * (c + d * t)⁻¹ * mul_inv_cancel₀ hu - b * (a + b * t)⁻¹ * mul_inv_cancel₀ hv

/-- `V ln y/g + C Φ/g` with `y = r/(q (a + b x))`, where `V'` is a multiple of `1/((a + b x)(c + d x))`. The function
`l` is `ln` or `ln |·|`. -/
theorem deriv_ln_reciprocal_parts {l V Φ : 𝕜 → 𝕜} {a b C g q r t w : 𝕜} (hu : a + b * t ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (hl : HasDerivAt l (r * (q * (a + b * t))⁻¹)⁻¹ (r * (q * (a + b * t))⁻¹))
    (hV : HasDerivAt V (C * w) t) (hΦ : HasDerivAt Φ (l (r * (q * (a + b * t))⁻¹) * w) t) :
    HasDerivAt (fun v => -(l (r * (q * (a + b * v))⁻¹) * V v * g⁻¹) + C * g⁻¹ * Φ v)
      (V t * (b * (a + b * t)⁻¹ * g⁻¹)) t := by
  have h1 := hl.comp t (logDeriv_const_mul r (logDeriv_inv (logDeriv_const_mul q (logDeriv_linear hu))
    (mul_ne_zero hq hu)))
  refine (((h1.fun_mul hV).mul_const g⁻¹).fun_neg.fun_add (hΦ.const_mul (C * g⁻¹))).congr_deriv ?_
  have h2 := mul_ne_zero hr (inv_ne_zero (mul_ne_zero hq hu))
  simp only [Function.comp_apply]
  generalize r * (q * (a + b * t))⁻¹ = y at h2 ⊢
  field_simp
  ring

/-- `(V ln y + α Φ₁ + β Φ₂)/g` with `y = f + g x`, where `V' = -(α w₁ + β w₂)`. The function `l` is `ln` or `ln |·|`. -/
theorem deriv_ln_linear_parts {l V Φ₁ Φ₂ : 𝕜 → 𝕜} {f g t w₁ w₂ α β : 𝕜} (hg : g ≠ 0) (hy : f + g * t ≠ 0)
    (hl : HasDerivAt l (f + g * t)⁻¹ (f + g * t)) (hV : HasDerivAt V (-(α * w₁ + β * w₂)) t)
    (h₁ : HasDerivAt Φ₁ (l (f + g * t) * w₁) t) (h₂ : HasDerivAt Φ₂ (l (f + g * t) * w₂) t) :
    HasDerivAt (fun v => (l (f + g * v) * V v + α * Φ₁ v + β * Φ₂ v) * g⁻¹) (V t * (f + g * t)⁻¹) t := by
  have h1 := hl.comp t (logDeriv_linear hy)
  refine ((((h1.fun_mul hV).fun_add (h₁.const_mul α)).fun_add (h₂.const_mul β)).mul_const g⁻¹).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- `v ^ m = 1/v ^ n` for `n + m = 0`. -/
theorem pow_of_add_eq_zero (A : PowerAlg I P) {v n m : 𝕜} (h : n + m = 0) (hv : P.powDefined v m) :
    P.powDefined v n ∧ P.pow v m = (P.pow v n)⁻¹ := by
  obtain rfl : n = m * ((-1 : ℤ) : 𝕜) := by push_cast; linear_combination h
  have := A.mul_int v m (-1) hv
  exact ⟨this.1, by rw [this.2, zpow_neg_one, inv_inv]⟩

/-- `ln (e u ^ n v ^ m)` and `ln (e u ^ n/v ^ n)` have values at the same points for `n + m = 0`. -/
theorem quotient_defined (A : PowerAlg I P) {e u v n m : 𝕜} (h : n + m = 0)
    (hd : P.powDefined u n ∧ P.powDefined v m) (hl : I.lnDefined (e * P.pow u n * P.pow v m)) :
    (P.powDefined u n ∧ P.powDefined v n ∧ (¬P.pow v n = 0 ∨ P.powDefined (P.pow v n) (-1))) ∧
      I.lnDefined (e * P.pow u n * (P.pow v n)⁻¹) := by
  obtain ⟨h1, h2⟩ := pow_of_add_eq_zero A h hd.2
  exact ⟨⟨hd.1, h1, .inl (A.ne_zero _ _ h1)⟩, h2 ▸ hl⟩

/-- `e u ^ k v ^ m = e (u/v) ^ k` for an integer `k = -m`. -/
theorem int_ratio (K : PowerCalc I P) {e u v n m : 𝕜} {k : ℤ} (hn : n = k) (h : n + m = 0) :
    e * P.pow u n * P.pow v m = e * P.pow (u * v⁻¹) n := by
  obtain rfl : m = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination h - hn
  rw [hn, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_neg, inv_zpow, mul_assoc]

/-- `y = (a + b x)/(c + d x)`. -/
theorem strict_ratio {𝕜 : Type} [RCLike 𝕜] (a b : 𝕜) {c d t : 𝕜} (h : c + d * t ≠ 0) :
    HasStrictDerivAt (fun x => (a + b * x) * (c + d * x)⁻¹)
      ((b * c + -(a * d)) * ((c + d * t) ^ 2)⁻¹) t := by
  refine ((hasStrictDerivAt_affine a b t).fun_mul
    (show HasStrictDerivAt (fun x => (c + d * x)⁻¹) (-((c + d * t) ^ 2)⁻¹ * d) t from
      (hasStrictDerivAt_inv h).comp t (hasStrictDerivAt_affine c d t))).congr_deriv ?_
  field_simp
  ring

/-- `b - d y`. -/
theorem ratio_complement {a b c d x : 𝕜} (h : c + d * x ≠ 0) :
    b + -(d * ((a + b * x) * (c + d * x)⁻¹)) = (b * c + -(a * d)) * (c + d * x)⁻¹ := by
  field_simp
  ring

/-- `b f - a g + (c g - d f) y`. -/
theorem ratio_linear {a b c d x : 𝕜} (f g : 𝕜) (h : c + d * x ≠ 0) :
    b * f + -(a * g) + (c * g + -(d * f)) * ((a + b * x) * (c + d * x)⁻¹) =
      (b * c + -(a * d)) * (f + g * x) * (c + d * x)⁻¹ := by
  field_simp
  ring

/-- `f + g x` as a multiple of `c + d x`. -/
theorem linear_multiple {c d f g : 𝕜} (x : 𝕜) (hd : d ≠ 0) (h : d * f + -(c * g) = 0) :
    f + g * x = g * d⁻¹ * (c + d * x) := by
  field_simp
  linear_combination h

/-- `(g u/b) ^ m / ((i v/d) ^ m (u/v) ^ m)` is locally constant for `u = a + b x`, `v = c + d x`. -/
theorem deriv_ratio_weight (K : PowerCalc I P) (A : PowerAlg I P) (C : 𝕜) {a b c d g i m t : 𝕜}
    (h1 : P.powDefined (g * (a + b * t) * b⁻¹) m) (h2 : P.powDefined (i * (c + d * t) * d⁻¹) m)
    (hy : P.powDefined ((a + b * t) * (c + d * t)⁻¹) m) :
    HasDerivAt (fun x => d ^ 2 * P.pow (g * (a + b * x) * b⁻¹) m *
      ((P.pow ((a + b * x) * (c + d * x)⁻¹) m)⁻¹ * ((P.pow (i * (c + d * x) * d⁻¹) m)⁻¹ * C))) 0 t := by
  have hu := right_ne_zero_of_mul (left_ne_zero_of_mul (K.ne_zero _ _ h1))
  have hv := right_ne_zero_of_mul (left_ne_zero_of_mul (K.ne_zero _ _ h2))
  have side (g : 𝕜) {a b : 𝕜} (hu : a + b * t ≠ 0) :
      HasDerivAt (fun x => g * (a + b * x) * b⁻¹) (g * (a + b * t) * b⁻¹ * (b * (a + b * t)⁻¹)) t :=
    ((logDeriv_const_mul g (logDeriv_linear hu)).mul_const b⁻¹).congr_deriv (by ring)
  have d1 := logDeriv_const_mul (d ^ 2) (logDeriv_pow K (side g hu) h1)
  have d2 := logDeriv_inv (logDeriv_pow K (side i hv) h2) (A.ne_zero _ _ h2)
  have d3 := logDeriv_inv (logDeriv_pow K
    (logDeriv_mul (logDeriv_linear hu) (logDeriv_inv (logDeriv_linear hv) hv)) hy) (A.ne_zero _ _ hy)
  exact (d1.fun_mul (d3.fun_mul (d2.mul_const C))).congr_deriv (by ring)

/-- `z ^ q = 1/(z ^ m z ^ 2)` for `m + q + 2 = 0`. -/
theorem pow_of_add_two (K : PowerCalc I P) (A : PowerAlg I P) {z m q : 𝕜} (h : m + q + 2 = 0)
    (hz : P.powDefined z q) : P.powDefined z m ∧ P.pow z q = (P.pow z m * z ^ 2)⁻¹ := by
  have hz0 := A.ne_zero _ _ hz
  have h1 := A.mul_int z q (-1) hz
  have h2 := A.add z (q * ((-1 : ℤ) : 𝕜)) ((-2 : ℤ) : 𝕜) h1.1 (K.int_defined _ _ (K.ne_zero _ _ hz))
  rw [show q * ((-1 : ℤ) : 𝕜) + ((-2 : ℤ) : 𝕜) = m by push_cast; linear_combination -h, h1.2,
    K.pow_int] at h2
  refine ⟨h2.1, ?_⟩
  have h3 := K.ne_zero _ _ hz
  rw [h2.2, zpow_neg_one, show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
  field_simp

/-- A function with a logarithmic derivative that is not zero varies. -/
theorem varies_of_logDeriv {t : ℂ} {f w : ℂ → ℂ} (h : ∀ᶠ v in 𝓝 t, HasDerivAt f (f v * w v) v ∧ f v ≠ 0)
    (hw : ∀ᶠ v in 𝓝[≠] t, w v ≠ 0) : Varies t f :=
  ⟨_, ((h.filter_mono nhdsWithin_le_nhds).and hw).mono fun _ h => ⟨h.1.1, mul_ne_zero h.1.2 h.2⟩⟩

/-- `p b/(a + b x) + q d/(c + d x)` is not zero near `t`, except perhaps at `t`. -/
theorem eventually_sum_ne_zero {a b c d p q t : ℂ} (h0 : b * c + -(a * d) ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hp : p ≠ 0) (h : ∀ᶠ v in 𝓝 t, a + b * v ≠ 0 ∧ c + d * v ≠ 0) :
    ∀ᶠ v in 𝓝[≠] t, p * (b * (a + b * v)⁻¹) + q * (d * (c + d * v)⁻¹) ≠ 0 := by
  have h1 : ∀ᶠ v in 𝓝[≠] t, (p * b * c + q * d * a) + b * d * (p + q) * v ≠ 0 := by
    rcases eq_or_ne (p + q) 0 with e | e
    · refine .of_forall fun v hv => mul_ne_zero hp h0 ?_
      obtain rfl : q = -p := by linear_combination e
      linear_combination hv
    · have e1 := mul_ne_zero (mul_ne_zero hb hd) e
      by_cases e2 : (p * b * c + q * d * a) + b * d * (p + q) * t = 0
      · filter_upwards [self_mem_nhdsWithin] with v hv hv'
        exact hv (sub_eq_zero.1 ((mul_eq_zero.1 (show b * d * (p + q) * (v - t) = 0 by
          linear_combination hv' - e2)).resolve_left e1))
      · exact nhdsWithin_le_nhds ((show Continuous fun v : ℂ =>
          (p * b * c + q * d * a) + b * d * (p + q) * v by fun_prop).continuousAt.eventually_ne e2)
  filter_upwards [h1, nhdsWithin_le_nhds h] with v h1 ⟨hu, hv⟩ h2
  exact h1 (by linear_combination (a + b * v) * (c + d * v) * h2 - p * b * (c + d * v) * mul_inv_cancel₀ hu -
    q * d * (a + b * v) * mul_inv_cancel₀ hv)

/-- `e (a + b x) ^ n (c + d x) ^ m` for `n + m = 0`. -/
theorem varies_two_powers {E : Ext ℂ} {a b c d e n m t : ℂ} (h0 : b * c + -(a * d) ≠ 0) (hn : n ≠ 0)
    (hm : n + m = 0) (h : ∀ᶠ v in 𝓝 t, ((PowerExt.complexWith E).powDefined (a + b * v) n ∧
      (PowerExt.complexWith E).powDefined (c + d * v) m) ∧
        e * (PowerExt.complexWith E).pow (a + b * v) n * (PowerExt.complexWith E).pow (c + d * v) m ≠ 0) :
    Varies t fun v => e * (PowerExt.complexWith E).pow (a + b * v) n * (PowerExt.complexWith E).pow (c + d * v) m :=
  have K := PowerCalc.complexWith E
  varies_of_logDeriv (h.mono fun _ h => ⟨logDeriv_mul (logDeriv_const_mul e
    (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ h.1.1)) h.1.1))
      (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ h.1.2)) h.1.2), h.2⟩)
    (nhdsWithin_le_nhds (h.mono fun v h => by
      have hu := K.ne_zero _ _ h.1.1
      have hv := K.ne_zero _ _ h.1.2
      rw [show n * (b * (a + b * v)⁻¹) + m * (d * (c + d * v)⁻¹) =
        n * (b * (a + b * v)⁻¹ + -(d * (c + d * v)⁻¹)) by linear_combination d * (c + d * v)⁻¹ * hm,
        ratio_difference hu hv]
      exact mul_ne_zero hn (mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hu hv)))))

/-- `e (f (a + b x) ^ p (c + d x) ^ q) ^ r`. -/
theorem varies_product {E : Ext ℂ} {a b c d e f p q r t : ℂ} (h0 : b * c + -(a * d) ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) (h : ∀ᶠ v in 𝓝 t, (((PowerExt.complexWith E).powDefined (a + b * v) p ∧
      (PowerExt.complexWith E).powDefined (c + d * v) q) ∧ (PowerExt.complexWith E).powDefined (f *
        (PowerExt.complexWith E).pow (a + b * v) p * (PowerExt.complexWith E).pow (c + d * v) q) r) ∧
          e * (PowerExt.complexWith E).pow (f * (PowerExt.complexWith E).pow (a + b * v) p *
            (PowerExt.complexWith E).pow (c + d * v) q) r ≠ 0) :
    Varies t fun v => e * (PowerExt.complexWith E).pow (f * (PowerExt.complexWith E).pow (a + b * v) p *
      (PowerExt.complexWith E).pow (c + d * v) q) r :=
  have K := PowerCalc.complexWith E
  varies_of_logDeriv (h.mono fun _ h => ⟨logDeriv_const_mul e (logDeriv_pow K (logDeriv_mul (logDeriv_const_mul f
    (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ h.1.1.1)) h.1.1.1))
      (logDeriv_pow K (logDeriv_linear (K.ne_zero _ _ h.1.1.2)) h.1.1.2)) h.1.2), h.2⟩)
    ((eventually_sum_ne_zero h0 hb hd hp (h.mono fun _ h =>
      ⟨K.ne_zero _ _ h.1.1.1, K.ne_zero _ _ h.1.1.2⟩)).mono fun _ h => mul_ne_zero hr h)

/-- `r/(q (a + b x))`. -/
theorem varies_reciprocal {a b q r t : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, a + b * v ≠ 0) : Varies t fun v => r * (q * (a + b * v))⁻¹ :=
  varies_of_logDeriv (h.mono fun _ h => ⟨logDeriv_const_mul r (logDeriv_inv (logDeriv_const_mul q
    (logDeriv_linear h)) (mul_ne_zero hq h)), mul_ne_zero hr (inv_ne_zero (mul_ne_zero hq h))⟩)
    (nhdsWithin_le_nhds (h.mono fun _ h => neg_ne_zero.2 (mul_ne_zero hb (inv_ne_zero h))))

end OSR.Toolkit
