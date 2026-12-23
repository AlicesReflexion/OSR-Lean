module

public import OSR.Toolkit.HypergeometricPFQ
public import OSR.Heads.HypergeometricPFQ
public import OSR.Heads.EulerGamma
public import OSR.Interp
public import OSR.HeadSemantics
public import OSR.FractionalPower.WithExt
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Toolkit.SlopeIntegral

@[expose] public section

/-!
# The entire `pFq` functions in RUBI's integrals

Written for a function `F` with the laws `PFQLaws`, so once for ℝ and ℂ.  `PFQCalc` reads the head.
-/

namespace OSR.Toolkit

open OSR Filter Topology

/-- `I` reads `HypergeometricPFQ` as `F`. -/
structure PFQCalc {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜)
    (F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜) : Prop extends PFQLaws F I.exp where
  head1 : ∀ a b c z, I.ext.head ⟨"rubi1", "HypergeometricPFQ"⟩ [1, a, b, c, z] = F {a} {b, c} z
  head2 : ∀ a a' b b' z, I.ext.head ⟨"rubi1", "HypergeometricPFQ"⟩ [2, a, a', b, b', z] =
    F {a, a'} {b, b'} z
  head3 : ∀ a a' a'' b b' b'' z,
    I.ext.head ⟨"rubi1", "HypergeometricPFQ"⟩ [3, a, a', a'', b, b', b'', z] =
      F {a, a', a''} {b, b', b''} z
  dom1 : ∀ a b c z, I.ext.headDefined ⟨"rubi1", "HypergeometricPFQ"⟩ [1, a, b, c, z] ↔
    (∀ m : ℕ, b ≠ -m) ∧ ∀ m : ℕ, c ≠ -m
  dom2 : ∀ a a' b b' z, I.ext.headDefined ⟨"rubi1", "HypergeometricPFQ"⟩ [2, a, a', b, b', z] ↔
    (∀ m : ℕ, b ≠ -m) ∧ ∀ m : ℕ, b' ≠ -m
  dom3 : ∀ a a' a'' b b' b'' z,
    I.ext.headDefined ⟨"rubi1", "HypergeometricPFQ"⟩ [3, a, a', a'', b, b', b'', z] ↔
      (∀ m : ℕ, b ≠ -m) ∧ (∀ m : ℕ, b' ≠ -m) ∧ ∀ m : ℕ, b'' ≠ -m

theorem pfqDomain_iff {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {p : 𝕜} {k : ℕ} {xs : List 𝕜} (hp : p = k)
    (hk : 2 * k + 1 ≤ xs.length) :
    Heads.PFQDomain (p :: xs) ↔ ∀ b ∈ (xs.drop k).dropLast, ∀ m : ℕ, b ≠ -m := by
  subst hp
  exact ⟨fun ⟨j, hj, _, h⟩ => by rwa [Nat.cast_injective hj], fun h => ⟨k, rfl, hk, h⟩⟩

theorem PFQCalc.real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.hypergeometricPFQ ∈ l)
    (hE : E.Admits HeadSem.real l) : PFQCalc (Interp.real.withExt E) realHypergeometricPFQ := by
  have h := hE Heads.hypergeometricPFQ hl _ rfl
  simp only [Ext.Gives, Heads.hypergeometricPFQ] at h
  refine
    { toPFQLaws := realHypergeometricPFQ_laws
      head1 := ?_, head2 := ?_, head3 := ?_, dom1 := ?_, dom2 := ?_, dom3 := ?_ }
  · exact fun a b c z => (h _).1.trans (by
      show Heads.pfqApply realHypergeometricPFQ ⌊(1 : ℝ)⌋₊ [a, b, c, z] = _
      rw [show ⌊(1 : ℝ)⌋₊ = 1 by simp]; rfl)
  · exact fun a a' b b' z => (h _).1.trans (by
      show Heads.pfqApply realHypergeometricPFQ ⌊(2 : ℝ)⌋₊ [a, a', b, b', z] = _
      rw [show ⌊(2 : ℝ)⌋₊ = 2 by simp]; rfl)
  · exact fun a a' a'' b b' b'' z => (h _).1.trans (by
      show Heads.pfqApply realHypergeometricPFQ ⌊(3 : ℝ)⌋₊ [a, a', a'', b, b', b'', z] = _
      rw [show ⌊(3 : ℝ)⌋₊ = 3 by simp]; rfl)
  · exact fun a b c z => (h _).2.trans
      ((pfqDomain_iff (k := 1) (by simp) (by simp)).trans (by simp))
  · exact fun a a' b b' z => (h _).2.trans
      ((pfqDomain_iff (k := 2) (by simp) (by simp)).trans (by simp))
  · exact fun a a' a'' b b' b'' z => (h _).2.trans
      ((pfqDomain_iff (k := 3) (by simp) (by simp)).trans (by simp))

theorem PFQCalc.complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.hypergeometricPFQ ∈ l)
    (hE : E.Admits HeadSem.complex l) :
    PFQCalc (Interp.complex.withExt E) hypergeometricPFQ := by
  have h := hE Heads.hypergeometricPFQ hl _ rfl
  simp only [Ext.Gives, Heads.hypergeometricPFQ] at h
  refine
    { toPFQLaws := hypergeometricPFQ_laws
      head1 := ?_, head2 := ?_, head3 := ?_, dom1 := ?_, dom2 := ?_, dom3 := ?_ }
  · exact fun a b c z => (h _).1.trans (by
      show Heads.pfqApply hypergeometricPFQ ⌊(1 : ℂ).re⌋₊ [a, b, c, z] = _
      rw [show ⌊(1 : ℂ).re⌋₊ = 1 by simp]; rfl)
  · exact fun a a' b b' z => (h _).1.trans (by
      show Heads.pfqApply hypergeometricPFQ ⌊(2 : ℂ).re⌋₊ [a, a', b, b', z] = _
      rw [show ⌊(2 : ℂ).re⌋₊ = 2 by simp]; rfl)
  · exact fun a a' a'' b b' b'' z => (h _).1.trans (by
      show Heads.pfqApply hypergeometricPFQ ⌊(3 : ℂ).re⌋₊ [a, a', a'', b, b', b'', z] = _
      rw [show ⌊(3 : ℂ).re⌋₊ = 3 by simp]; rfl)
  · exact fun a b c z => (h _).2.trans
      ((pfqDomain_iff (k := 1) (by simp) (by simp)).trans (by simp))
  · exact fun a a' b b' z => (h _).2.trans
      ((pfqDomain_iff (k := 2) (by simp) (by simp)).trans (by simp))
  · exact fun a a' a'' b b' b'' z => (h _).2.trans
      ((pfqDomain_iff (k := 3) (by simp) (by simp)).trans (by simp))

/-! ### Closed forms -/

section

variable {𝕜 : Type} [RCLike 𝕜] {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {e : 𝕜 → 𝕜}

theorem half_ne (m : ℕ) : (2⁻¹ : 𝕜) ≠ -m := fun h => by
  have h1 : ((1 + 2 * m : ℕ) : 𝕜) = 0 := by push_cast; linear_combination 2 * h
  have := Nat.cast_eq_zero.1 h1
  omega

theorem one_ne (m : ℕ) : (1 : 𝕜) ≠ -m := fun h => by
  have h1 : ((1 + m : ℕ) : 𝕜) = 0 := by push_cast; linear_combination h
  have := Nat.cast_eq_zero.1 h1
  omega

theorem two_ne (m : ℕ) : (2 : 𝕜) ≠ -m := fun h => by
  have h1 : ((2 + m : ℕ) : 𝕜) = 0 := by push_cast; linear_combination h
  have := Nat.cast_eq_zero.1 h1
  omega

theorem three_half_ne (m : ℕ) : (3 / 2 : 𝕜) ≠ -m := fun h => by
  have h1 : ((3 + 2 * m : ℕ) : 𝕜) = 0 := by push_cast; linear_combination 2 * h
  have := Nat.cast_eq_zero.1 h1
  omega

/-- Two functions with one derivative and one value at `0` agree. -/
theorem eq_of_hasDerivAt {f g f' : 𝕜 → 𝕜} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hg : ∀ u, HasDerivAt g (f' u) u) (h0 : f 0 = g 0) (u : 𝕜) : f u = g u := by
  have h := is_const_of_deriv_eq_zero (𝕜 := 𝕜) (f := fun u => f u - g u)
    (fun u => ((hf u).fun_sub (hg u)).differentiableAt)
    (fun u => by simpa using ((hf u).fun_sub (hg u)).deriv) u 0
  simpa [h0, sub_eq_zero] using h

/-- `u S(c u²)` for a pair of parameters `1/2; 3/2`. -/
theorem PFQLaws.odd (L : PFQLaws F e) {a b : Multiset 𝕜} (h : a.card ≤ b.card) (c u : 𝕜) :
    HasDerivAt (fun v => v * F (2⁻¹ ::ₘ a) (3 / 2 ::ₘ b) (c * v ^ 2)) (F a b (c * u ^ 2)) u := by
  obtain ⟨d, h1, h2⟩ := L.step h half_ne (c * u ^ 2)
  rw [show (2⁻¹ : 𝕜) + 1 = 3 / 2 by norm_num] at h1 h2
  refine ((hasDerivAt_id' u).fun_mul (h1.comp u ((hasDerivAt_pow 2 u).const_mul c))).congr_deriv ?_
  simp only [Function.comp]
  push_cast
  linear_combination 2 * h2

/-- `u² S(c u²)` for a pair of parameters `1; 2`. -/
theorem PFQLaws.even (L : PFQLaws F e) {a b : Multiset 𝕜} (h : a.card ≤ b.card) (c u : 𝕜) :
    HasDerivAt (fun v => v ^ 2 * F (1 ::ₘ a) (2 ::ₘ b) (c * v ^ 2)) (2 * u * F a b (c * u ^ 2)) u := by
  obtain ⟨d, h1, h2⟩ := L.step h one_ne (c * u ^ 2)
  rw [show (1 : 𝕜) + 1 = 2 by norm_num] at h1 h2
  refine ((hasDerivAt_pow 2 u).fun_mul (h1.comp u ((hasDerivAt_pow 2 u).const_mul c))).congr_deriv ?_
  simp only [Function.comp]
  push_cast
  linear_combination 2 * u * h2

/-- `u S(c u)` for a pair of parameters `1; 2`. -/
theorem PFQLaws.linear (L : PFQLaws F e) {a b : Multiset 𝕜} (h : a.card ≤ b.card) (c u : 𝕜) :
    HasDerivAt (fun v => v * F (1 ::ₘ a) (2 ::ₘ b) (c * v)) (F a b (c * u)) u := by
  obtain ⟨d, h1, h2⟩ := L.step h one_ne (c * u)
  rw [show (1 : 𝕜) + 1 = 2 by norm_num] at h1 h2
  refine ((hasDerivAt_id' u).fun_mul (h1.comp u ((hasDerivAt_id' u).const_mul c))).congr_deriv ?_
  simp only [Function.comp]
  linear_combination h2

/-- `E(u) = u ₁F₁(1; 3/2; c u²)` solves `E' = 1 + 2 c u E`. -/
theorem PFQLaws.dawson (L : PFQLaws F e) (c u : 𝕜) :
    HasDerivAt (fun v => v * F {1} {3 / 2} (c * v ^ 2))
      (1 + 2 * c * u * (u * F {1} {3 / 2} (c * u ^ 2))) u := by
  obtain ⟨d, h1, h2⟩ := L.one half_ne (c * u ^ 2)
  rw [show (2⁻¹ : 𝕜) + 1 = 3 / 2 by norm_num] at h1 h2
  refine ((hasDerivAt_id' u).fun_mul (h1.comp u ((hasDerivAt_pow 2 u).const_mul c))).congr_deriv ?_
  simp only [Function.comp]
  push_cast
  linear_combination 2 * h2

/-- A function with `erf' = k e^(c u²)` is `k u ₁F₁(1/2; 3/2; c u²)`. -/
theorem PFQLaws.erf (L : PFQLaws F e) {erf : 𝕜 → 𝕜} {k c : 𝕜} (h0 : erf 0 = 0)
    (hd : ∀ u, HasDerivAt erf (k * e (c * u ^ 2)) u) (u : 𝕜) :
    erf u = k * (u * F {2⁻¹} {3 / 2} (c * u ^ 2)) :=
  eq_of_hasDerivAt hd (fun u => by
    have h := (L.odd (a := 0) (b := 0) le_rfl c u).const_mul k
    rwa [L.exp] at h) (by simp [h0]) u

/-- Two solutions of `E' = q + p' E` with one value at `0` agree. -/
theorem eq_of_linear_ode {f g p : 𝕜 → 𝕜} (he : ∀ z, HasDerivAt e (e z) z) (he0 : ∀ z, e z ≠ 0)
    {p' : 𝕜 → 𝕜} {q : 𝕜 → 𝕜} (hp : ∀ u, HasDerivAt p (p' u) u)
    (hf : ∀ u, HasDerivAt f (q u + p' u * f u) u) (hg : ∀ u, HasDerivAt g (q u + p' u * g u) u)
    (h0 : f 0 = g 0) (u : 𝕜) : f u = g u := by
  have key : ∀ {f : 𝕜 → 𝕜}, (∀ u, HasDerivAt f (q u + p' u * f u) u) → ∀ u,
      HasDerivAt (fun u => e (-p u) * f u) (e (-p u) * q u) u := fun hf u => by
    refine (((he _).comp u (hp u).fun_neg).fun_mul (hf u)).congr_deriv ?_
    simp only [Function.comp]
    ring
  exact mul_left_cancel₀ (he0 _) (eq_of_hasDerivAt (key hf) (key hg) (by simp [h0]) u)

/-- `erf(u) e^(-c u²) = k u ₁F₁(1; 3/2; -c u²)` for a function with `erf' = k e^(c u²)`. -/
theorem PFQLaws.erf_mul_exp (L : PFQLaws F e) (he : ∀ z, HasDerivAt e (e z) z)
    (hm : ∀ z, e (-z) * e z = 1) {erf : 𝕜 → 𝕜} {k c c' : 𝕜} (hc : c' = -c) (h0 : erf 0 = 0)
    (hd : ∀ u, HasDerivAt erf (k * e (c * u ^ 2)) u) (u : 𝕜) :
    erf u * e (c' * u ^ 2) = k * (u * F {1} {3 / 2} (c' * u ^ 2)) := by
  subst hc
  have h1 : ∀ u : 𝕜, HasDerivAt (fun v => -c * v ^ 2) (2 * -c * u) u := fun u =>
    ((hasDerivAt_pow 2 u).const_mul (-c)).congr_deriv (by push_cast; ring)
  refine eq_of_linear_ode (f := fun u => erf u * e (-c * u ^ 2))
    (g := fun u => k * (u * F {1} {3 / 2} (-c * u ^ 2))) (q := fun _ => k) he (fun z => right_ne_zero_of_mul_eq_one (hm z)) h1
    (fun u => ?_) (fun u => ?_) (by simp [h0]) u
  · refine ((hd u).fun_mul ((he _).comp u (h1 u))).congr_deriv ?_
    have h2 := hm (c * u ^ 2)
    simp only [Function.comp]
    rw [← neg_mul] at h2
    linear_combination k * h2
  · exact ((L.dawson (-c) u).const_mul k).congr_deriv (by ring)

/-- `z ₁F₁(1; 2; z) = eᶻ - 1`. -/
theorem PFQLaws.mul_one_two (L : PFQLaws F e) (he : ∀ z, HasDerivAt e (e z) z) (h0 : e 0 = 1) (z : 𝕜) :
    z * F {1} {2} z = e z - 1 := by
  refine eq_of_hasDerivAt (f := fun z => z * F {1} {2} z) (f' := e) (fun u => ?_) (fun u => (he u).sub_const 1) ?_ z
  · have h := L.linear (a := 0) (b := 0) le_rfl 1 u
    simpa [L.exp] using h
  · simp [h0]

theorem PFQLaws.one_two_zero (L : PFQLaws F e) : F {1} {2} 0 = 1 := by
  obtain ⟨d, -, h⟩ := L.one one_ne 0
  rw [show (1 : 𝕜) + 1 = 2 by norm_num] at h
  simpa using h

/-- `∫₀ᵘ f(t)/t dt` for `f(t) = (e(c t) - e(-c t))/(2 c)`: `SinhIntegral` and `SinIntegral`. -/
theorem PFQLaws.slope_odd (L : PFQLaws F e) (he : ∀ z, HasDerivAt e (e z) z) (h0 : e 0 = 1)
    {f S : 𝕜 → 𝕜} {c : 𝕜} (hc : c ≠ 0) (hf : ∀ u, f u = (e (c * u) - e (-c * u)) / (2 * c))
    (hS0 : S 0 = 0) (hS : ∀ u, HasDerivAt S (dslope f 0 u) u) (u : 𝕜) :
    S u = u * (F {1, 1} {2, 2} (c * u) + F {1, 1} {2, 2} (-c * u)) / 2 := by
  refine eq_of_hasDerivAt (g := fun u => u * (F {1, 1} {2, 2} (c * u) + F {1, 1} {2, 2} (-c * u)) / 2) hS (fun u => ?_) (by simp [hS0]) u
  have h1 := ((L.linear (a := {1}) (b := {2}) (by simp) c u).fun_add
    (L.linear (a := {1}) (b := {2}) (by simp) (-c) u)).div_const 2
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons]; ring)
  rcases eq_or_ne u 0 with rfl | hu
  · have h2 : HasDerivAt f 1 0 := by
      have h3 := (((he (c * 0)).comp 0 ((hasDerivAt_id' 0).const_mul c)).fun_sub
        ((he (-c * 0)).comp 0 ((hasDerivAt_id' 0).const_mul (-c)))).div_const (2 * c)
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall hf)
      simp only [mul_zero, h0]
      field_simp
      ring
    rw [dslope_same, h2.deriv, mul_zero, mul_zero, L.one_two_zero]
    norm_num
  · have h2 := L.mul_one_two he h0 (c * u)
    have h3 := L.mul_one_two he h0 (-c * u)
    have hf0 : f 0 = 0 := by simp [hf]
    rw [dslope_zero_eq f hu, hf0, hf]
    simp only [neg_mul] at h2 h3 ⊢
    field_simp
    linear_combination h2 - h3

/-- `∫₀ᵘ (f(t) - 1)/t dt` for `f(t) = (e(c t) + e(-c t))/2`: `CoshIntegral` and `CosIntegral`. -/
theorem PFQLaws.slope_even (L : PFQLaws F e) (he : ∀ z, HasDerivAt e (e z) z) (h0 : e 0 = 1)
    {f S : 𝕜 → 𝕜} {c : 𝕜} (hf : ∀ u, f u = (e (c * u) + e (-c * u)) / 2)
    (hS0 : S 0 = 0) (hS : ∀ u, HasDerivAt S (dslope f 0 u) u) (u : 𝕜) :
    S u = c * u * (F {1, 1} {2, 2} (c * u) - F {1, 1} {2, 2} (-c * u)) / 2 := by
  refine eq_of_hasDerivAt (g := fun u => c * u * (F {1, 1} {2, 2} (c * u) - F {1, 1} {2, 2} (-c * u)) / 2) hS (fun u => ?_) (by simp [hS0]) u
  have h1 := ((L.linear (a := {1}) (b := {2}) (by simp) c u).fun_sub
    (L.linear (a := {1}) (b := {2}) (by simp) (-c) u)).const_mul (c / 2)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons]; ring)
  rcases eq_or_ne u 0 with rfl | hu
  · have h2 : HasDerivAt f 0 0 := by
      have h3 := (((he (c * 0)).comp 0 ((hasDerivAt_id' 0).const_mul c)).fun_add
        ((he (-c * 0)).comp 0 ((hasDerivAt_id' 0).const_mul (-c)))).div_const 2
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall hf)
      simp only [mul_zero, h0]
      ring
    rw [dslope_same, h2.deriv]
    simp
  · have h2 := L.mul_one_two he h0 (c * u)
    have h3 := L.mul_one_two he h0 (-c * u)
    have hf0 : f 0 = 1 := by simp [hf, h0]
    rw [dslope_zero_eq f hu, hf0, hf]
    simp only [neg_mul] at h2 h3 ⊢
    field_simp
    linear_combination h2 + h3

/-- `₂F₂(1, 1; 2, 2)` integrated over `x`: `v ₃F₃(1, 1, 1; 2, 2, 2; c v)`. -/
theorem PFQLaws.linear3 (L : PFQLaws F e) (c u : 𝕜) :
    HasDerivAt (fun v => v * F {1, 1, 1} {2, 2, 2} (c * v)) (F {1, 1} {2, 2} (c * u)) u :=
  L.linear (a := {1, 1}) (b := {2, 2}) (by simp) c u

/-- `S(b x)/x` for `S(u) = u (G(c u) + G(-c u))/2`, `G = ₂F₂(1, 1; 2, 2)`. -/
theorem PFQLaws.odd_over_x (L : PFQLaws F e) (c b : 𝕜) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => 2⁻¹ * b * v * F {1, 1, 1} {2, 2, 2} (-c * b * v) +
        2⁻¹ * b * v * F {1, 1, 1} {2, 2, 2} (c * b * v))
      (b * t * (F {1, 1} {2, 2} (c * (b * t)) + F {1, 1} {2, 2} (-c * (b * t))) / 2 * t⁻¹) t := by
  refine ((((L.linear3 (-c * b) t).const_mul (2⁻¹ * b)).fun_add
    ((L.linear3 (c * b) t).const_mul (2⁻¹ * b))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by ring)
  rw [← mul_assoc c, ← mul_assoc (-c)]
  field_simp
  ring

/-- `(γ + ln u + S(u))/x` at `u = b x`, for `S(u) = c u (G(c u) - G(-c u))/2`. -/
theorem PFQLaws.even_over_x (L : PFQLaws F e) (c b g : 𝕜) {l : 𝕜 → 𝕜} {t : 𝕜} (ht : t ≠ 0)
    (hb : b ≠ 0) (h1 : HasDerivAt l t⁻¹ t) (h2 : HasDerivAt l (b * t)⁻¹ (b * t)) :
    HasDerivAt (fun v => -(2⁻¹ * c * b * v * F {1, 1, 1} {2, 2, 2} (-c * b * v)) +
        2⁻¹ * c * b * v * F {1, 1, 1} {2, 2, 2} (c * b * v) + g * l v + 2⁻¹ * l (b * v) ^ 2)
      ((g + l (b * t) + c * (b * t) * (F {1, 1} {2, 2} (c * (b * t)) -
        F {1, 1} {2, 2} (-c * (b * t))) / 2) * t⁻¹) t := by
  have h3 := (h2.comp t ((hasDerivAt_id' t).const_mul b)).fun_pow 2
  refine (((((L.linear3 (c * b) t).const_mul (2⁻¹ * c * b)).fun_sub
    ((L.linear3 (-c * b) t).const_mul (2⁻¹ * c * b))).fun_add ((h1.const_mul g).fun_add
      (h3.const_mul 2⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp]; ring)
  rw [← mul_assoc c, ← mul_assoc (-c)]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

/-- `(-γ - ln u + u G(-u))/x` at `u = b x`: the rule for `Γ(0, b x)/x`. -/
theorem PFQLaws.gamma_over_x (L : PFQLaws F e) (b g : 𝕜) {l : 𝕜 → 𝕜} {t : 𝕜} (ht : t ≠ 0)
    (hb : b ≠ 0) (h1 : HasDerivAt l t⁻¹ t) (h2 : HasDerivAt l (b * t)⁻¹ (b * t)) :
    HasDerivAt (fun v => b * v * F {1, 1, 1} {2, 2, 2} (-(b * v)) + -(g * l v) +
        -(2⁻¹ * l (b * v) ^ 2))
      ((-g - l (b * t) + b * t * F {1, 1} {2, 2} (-(b * t))) * t⁻¹) t := by
  have h3 := (h2.comp t ((hasDerivAt_id' t).const_mul b)).fun_pow 2
  refine ((((L.linear3 (-b) t).const_mul b).fun_sub ((h1.const_mul g).fun_add
      (h3.const_mul 2⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp, neg_mul]; ring)
  simp only [Function.comp, neg_mul]
  push_cast
  field_simp
  ring

end

/-- `cos θ C + sin θ S ± i (cos θ S - sin θ C) = u ₁F₁(1; 3/2; ∓i π u²/2)` for the Fresnel integrals
`C`, `S` at `u` and `θ = π u²/2`. -/
theorem fresnel_dawson {s : ℂ} (hs : s ^ 2 = 1) (u : ℂ) :
    (Complex.cos (Real.pi * u ^ 2 / 2) * Heads.complexFresnelC u +
      Complex.sin (Real.pi * u ^ 2 / 2) * Heads.complexFresnelS u) +
      s * Complex.I * (Complex.cos (Real.pi * u ^ 2 / 2) * Heads.complexFresnelS u -
        Complex.sin (Real.pi * u ^ 2 / 2) * Heads.complexFresnelC u) =
    u * hypergeometricPFQ {1} {3 / 2} (-(s * Complex.I * Real.pi / 2) * u ^ 2) := by
  have hθ : ∀ u : ℂ, HasDerivAt (fun u : ℂ => Real.pi * u ^ 2 / 2) (Real.pi * u) u := fun u =>
    (((hasDerivAt_pow 2 u).const_mul (Real.pi : ℂ)).div_const 2).congr_deriv (by push_cast; ring)
  refine eq_of_linear_ode (𝕜 := ℂ) (e := Complex.exp) (q := fun _ => 1)
    (f := fun u => (Complex.cos (Real.pi * u ^ 2 / 2) * Heads.complexFresnelC u +
      Complex.sin (Real.pi * u ^ 2 / 2) * Heads.complexFresnelS u) +
      s * Complex.I * (Complex.cos (Real.pi * u ^ 2 / 2) * Heads.complexFresnelS u -
        Complex.sin (Real.pi * u ^ 2 / 2) * Heads.complexFresnelC u))
    (g := fun u => u * hypergeometricPFQ {1} {3 / 2} (-(s * Complex.I * Real.pi / 2) * u ^ 2))
    (p := fun u => -(s * Complex.I * Real.pi / 2) * u ^ 2)
    (p' := fun u => 2 * -(s * Complex.I * Real.pi / 2) * u) Complex.hasDerivAt_exp
    Complex.exp_ne_zero
    (fun u => ((hasDerivAt_pow 2 u).const_mul _).congr_deriv (by push_cast; ring)) (fun u => ?_)
    (hypergeometricPFQ_laws.dawson _) ?_ u
  swap
  · simp [Heads.complexFresnelC, Heads.complexFresnelS, ThirdParty.LeanDLMF.primitive]
  have hc := (Complex.hasDerivAt_cos _).comp u (hθ u)
  have hs' := (Complex.hasDerivAt_sin _).comp u (hθ u)
  have hC := Heads.hasDerivAt_complexFresnelC u
  have hS := Heads.hasDerivAt_complexFresnelS u
  refine (((hc.fun_mul hC).fun_add (hs'.fun_mul hS)).fun_add
    (((hc.fun_mul hS).fun_sub (hs'.fun_mul hC)).const_mul (s * Complex.I))).congr_deriv ?_
  simp only [Function.comp]
  have h1 := Complex.sin_sq_add_cos_sq (Real.pi * u ^ 2 / 2)
  have h2 : (s * Complex.I) ^ 2 = -1 := by rw [mul_pow, hs, Complex.I_sq, one_mul]
  linear_combination h1 + Real.pi * u * (Complex.cos (Real.pi * u ^ 2 / 2) *
    Heads.complexFresnelS u - Complex.sin (Real.pi * u ^ 2 / 2) * Heads.complexFresnelC u) * h2

/-! ### The domain of the logarithm -/

/-- `D` is where the logarithm of `I` is differentiable: `x > 0`, or off the cut. -/
structure LogDomain {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (D : Set 𝕜) : Prop where
  ln : ∀ z ∈ D, HasDerivAt I.ln z⁻¹ z
  dom : ∀ z ∈ D, I.lnDefined z
  ne_zero : ∀ z ∈ D, z ≠ 0
  pos : ∀ b x, I.lt 0 b → b * x ∈ D → b ≠ 0 ∧ x ∈ D

theorem LogDomain.real (E : Ext ℝ) : LogDomain (Interp.real.withExt E) (Set.Ioi 0) where
  ln _ h := Real.hasDerivAt_log (ne_of_gt h)
  dom _ h := h
  ne_zero _ h := ne_of_gt h
  pos _ _ hb h := ⟨ne_of_gt hb, pos_of_mul_pos_right h (le_of_lt hb)⟩

theorem LogDomain.complex (E : Ext ℂ) :
    LogDomain (Interp.complex.withExt E) Complex.slitPlane where
  ln _ h := Complex.hasDerivAt_log h
  dom _ h := Complex.slitPlane_ne_zero h
  ne_zero _ h := Complex.slitPlane_ne_zero h
  pos b x hb h := by
    have h1 : 0 < b.re := by simpa using hb.2.2
    have h2 : b.im = 0 := by simpa using hb.2.1
    refine ⟨fun h0 => by simp [h0] at h1, ?_⟩
    rw [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, h2] at h
    simp only [zero_mul, sub_zero, add_zero] at h
    exact h.imp (fun h => pos_of_mul_pos_right h h1.le) right_ne_zero_of_mul

/-! ### The trigonometric and hyperbolic integrals -/

/-- `I` reads the head `s` as `S(u) = u (G(c u) + G(-c u))/2`, `G = ₂F₂(1, 1; 2, 2)`:
`SinhIntegral` for `c = 1`, `SinIntegral` for `c = i`. -/
structure OddIntegral {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜)
    (F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜) (s : OMSymbol) (S : 𝕜 → 𝕜) (c : 𝕜) : Prop where
  head : ∀ z, I.ext.head s [z] = S z
  dom : ∀ z, I.ext.headDefined s [z]
  eq : ∀ u, S u = u * (F {1, 1} {2, 2} (c * u) + F {1, 1} {2, 2} (-c * u)) / 2

/-- `I` reads the head `s` as `S(u) = γ + ln u + c u (G(c u) - G(-c u))/2` on `D`:
`CoshIntegral` for `c = 1`, `CosIntegral` for `c = i`. -/
structure EvenIntegral {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜)
    (F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜) (s : OMSymbol) (S : 𝕜 → 𝕜) (c : 𝕜) (γ : 𝕜)
    (D : Set 𝕜) : Prop extends LogDomain I D where
  head : ∀ z, I.ext.head s [z] = S z
  dom_iff : ∀ z, I.ext.headDefined s [z] ↔ z ∈ D
  gamma : I.ext.head ⟨"nums1", "gamma"⟩ [] = γ
  gamma_dom : I.ext.headDefined ⟨"nums1", "gamma"⟩ []
  eq : ∀ u ∈ D, S u =
    γ + I.ln u + c * u * (F {1, 1} {2, 2} (c * u) - F {1, 1} {2, 2} (-c * u)) / 2

end OSR.Toolkit
