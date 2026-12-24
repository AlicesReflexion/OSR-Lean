module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section
noncomputable section

/-!
# Products `(α + β x) (c + d x²)ᵖ exp(n Y)`, where `Y' = k/(c + d x²)`

`Y` can be an inverse tangent, cotangent, hyperbolic tangent, or hyperbolic cotangent of a multiple of `x`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem hasDerivAt_quadratic (c d t : 𝕜) : HasDerivAt (fun v => c + d * v ^ 2) (2 * d * t) t :=
  (((hasDerivAt_pow 2 t).const_mul d).const_add c).congr_deriv (by
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring)

theorem Laws.deriv_exp_mul (L : Laws I P) {Y : 𝕜 → 𝕜} {Y' n t : 𝕜} (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun v => I.exp (n * Y v)) (I.exp (n * Y t) * (n * Y')) t :=
  (L.fn.exp _).comp t (hY.const_mul n)

/-- With the power `(c + d x²)ᵖ⁺¹`. -/
theorem Laws.deriv_linear_pow_exp (L : Laws I P) {Y : 𝕜 → 𝕜} {k c d n p t : 𝕜} (α β : 𝕜)
    (hY : HasDerivAt Y (k * (c + d * t ^ 2)⁻¹) t) (hp : P.powDefined (c + d * t ^ 2) p) :
    HasDerivAt (fun v => (α + β * v) * P.pow (c + d * v ^ 2) (p + 1) * I.exp (n * Y v))
      ((β * (c + d * t ^ 2) + (α + β * t) * (2 * (p + 1) * d * t + n * k)) *
        P.pow (c + d * t ^ 2) p * I.exp (n * Y t)) t := by
  have u0 := L.pow.ne_zero _ _ hp
  have h1 : P.powDefined (c + d * t ^ 2) (p + 1) := L.pow.defined_of_eq 1 hp (by push_cast; ring)
  have e1 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) := by
    simpa using L.pow.pow_eq (p := p) (q := p + 1) 1 u0 (by push_cast; ring)
  have dl : HasDerivAt (fun v => α + β * v) β t := by
    simpa using ((hasDerivAt_id' t).const_mul β).const_add α
  refine ((dl.fun_mul (L.deriv_pow (hasDerivAt_quadratic c d t) (.inr h1))).fun_mul
    (L.deriv_exp_mul (n := n) hY)).congr_deriv ?_
  simp only [add_neg_cancel_right, e1]
  generalize I.exp (n * Y t) = E
  generalize P.pow (c + d * t ^ 2) p = Q
  generalize c + d * t ^ 2 = u at u0 ⊢
  field_simp
  ring

/-- With `1/√(c + d x²)`; the derivative has `(c + d x²)^(3/2)` in the denominator. -/
theorem Laws.deriv_linear_root_exp [CharZero 𝕜] (L : Laws I P) {Y : 𝕜 → 𝕜} {k c d n t : 𝕜} (α β : 𝕜)
    (hY : HasDerivAt Y (k * (c + d * t ^ 2)⁻¹) t) (hr : I.rootDefined (c + d * t ^ 2) 2)
    (u0 : c + d * t ^ 2 ≠ 0) :
    HasDerivAt (fun v => (α + β * v) * I.exp (n * Y v) * (I.root (c + d * v ^ 2) 2)⁻¹)
      ((β * (c + d * t ^ 2) + (α + β * t) * (n * k - d * t)) *
        (I.exp (n * Y t) * (I.root (c + d * t ^ 2) 2 * (c + d * t ^ 2))⁻¹)) t := by
  have r0 := L.root_ne hr u0
  have dl : HasDerivAt (fun v => α + β * v) β t := by
    simpa using ((hasDerivAt_id' t).const_mul β).const_add α
  have sU : SlopeAt (fun v => c + d * v ^ 2) (2 * d * t * (c + d * t ^ 2)⁻¹) t :=
    ⟨u0, (hasDerivAt_quadratic c d t).congr_deriv (by beta_reduce; field_simp)⟩
  refine ((dl.fun_mul (L.deriv_exp_mul (n := n) hY)).fun_mul (sU.root L hr).inv.2).congr_deriv ?_
  beta_reduce
  generalize I.exp (n * Y t) = E
  generalize I.root (c + d * t ^ 2) 2 = r at r0 ⊢
  generalize c + d * t ^ 2 = u at u0 ⊢
  field_simp
  ring

/-- `u^(3/2) = √u u`. -/
theorem Laws.pow_three_halves [CharZero 𝕜] (L : Laws I P) {u : 𝕜} (h : P.powDefined u (3 * 2⁻¹)) :
    I.rootDefined u 2 ∧ u ≠ 0 ∧ P.pow u (3 * 2⁻¹) = I.root u 2 * u := by
  have u0 := L.pow.ne_zero _ _ h
  refine ⟨L.root_of_half _ _ 2 h (by push_cast; norm_num), u0, ?_⟩
  rw [← L.pow_half _ u0]
  simpa using L.pow.pow_eq (p := 2⁻¹) (q := 3 * 2⁻¹) 1 u0 (by push_cast; norm_num)

/-- The same for the reading of the exponent `3/2`, which would also allow an integer. -/
theorem Laws.pow_three_halves_of [CharZero 𝕜] (L : Laws I P) {u : 𝕜} {q : ℤ → Prop}
    (h : (∃ n : ℤ, (3 * 2⁻¹ : 𝕜) = n ∧ q n) ∨ P.powDefined u (3 * 2⁻¹)) :
    I.rootDefined u 2 ∧ u ≠ 0 ∧ P.pow u (3 * 2⁻¹) = I.root u 2 * u := by
  refine L.pow_three_halves (h.resolve_left ?_)
  rintro ⟨n, h1, -⟩
  have h2 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have := Int.cast_injective h2
  omega

theorem hasDerivAt_arctan_quadratic (A : ArctanCalc I) {a c d t : 𝕜} (hd : d = a ^ 2 * c) (h : I.arctanDefined (a * t))
    (u0 : c + d * t ^ 2 ≠ 0) :
    HasDerivAt (fun v => I.arctan (a * v)) (a * c * (c + d * t ^ 2)⁻¹) t := by
  subst hd
  exact ((A.arctan _ h).comp t (by simpa using (hasDerivAt_id' t).const_mul a)).congr_deriv (by
    have h1 := A.ne _ h
    have e : c + a ^ 2 * c * t ^ 2 = c * (1 + (a * t) ^ 2) := by ring
    rw [e] at u0 ⊢
    have c0 := left_ne_zero_of_mul u0
    generalize 1 + (a * t) ^ 2 = z at h1 ⊢
    field_simp)

theorem hasDerivAt_arccot_quadratic (A : ArctanCalc I) {a c d t : 𝕜} (hd : d = a ^ 2 * c) (w0 : a * t ≠ 0)
    (h : I.arctanDefined (a * t)⁻¹) (u0 : c + d * t ^ 2 ≠ 0) :
    HasDerivAt (fun v => I.arctan (a * v)⁻¹) (-(a * c) * (c + d * t ^ 2)⁻¹) t := by
  subst hd
  exact ((A.arctan _ h).comp t ((by simpa using (hasDerivAt_id' t).const_mul a :
    HasDerivAt (fun v => a * v) a t).fun_inv w0)).congr_deriv (by
    have h1 := A.ne _ h
    have e : c + a ^ 2 * c * t ^ 2 = c * (1 + (a * t) ^ 2) := by ring
    have e2 : 1 + (a * t)⁻¹ ^ 2 = (1 + (a * t) ^ 2) * ((a * t) ^ 2)⁻¹ := by
      generalize a * t = w at w0 ⊢
      field_simp
      ring
    rw [e] at u0 ⊢
    rw [e2] at h1 ⊢
    have c0 := left_ne_zero_of_mul u0
    have z0 := left_ne_zero_of_mul h1
    generalize 1 + (a * t) ^ 2 = z at z0 ⊢
    generalize a * t = w at w0 ⊢
    field_simp)

end OSR.Toolkit
