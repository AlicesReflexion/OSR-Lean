module

public import OSR.Toolkit.EllipticPiQuartic
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # Rules with `EllipticPi` and three roots of polynomials, over ℂ

The integral of `√(d + e x)/(√(f + g x) √(a + b x + c x²))` is a factor with a constant square times
`Π(n; arcsin w | m)` with `w² = P (f + g x)/(Q (d + e x))`. -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology
/-- `y ↦ α + β y` varies. -/
theorem linear_varies {t α β : ℂ} (h : β ≠ 0) : Varies t fun v => α + β * v :=
  ⟨fun _ => β, .of_forall fun v => ⟨by simpa using ((hasDerivAt_id' v).const_mul β).const_add α, h⟩⟩

/-- A quotient of linear functions varies, or it is the constant 1 where the cut has that value. -/
theorem linears_mixed {t A B d e k : ℂ} (hk : B * d + -(A * e) = k)
    (h1 : k = 0 → ∀ᶠ v in 𝓝 t, A + B * v = d + e * v) (hd : ∀ᶠ v in 𝓝 t, d + e * v ≠ 0) :
    Varies t (fun v => (A + B * v) * (d + e * v)⁻¹) ∨
      ∀ᶠ v in 𝓝 t, (A + B * v) * (d + e * v)⁻¹ ∈ Complex.slitPlane := by
  by_cases h0 : k = 0
  · refine .inr ((h1 h0).and hd |>.mono fun v hv => ?_)
    rw [hv.1, mul_inv_cancel₀ hv.2]; simp
  · exact .inl ((show Varies t (fun v => v) by simpa using linear_varies (α := 0) one_ne_zero).ratio
      (hk ▸ h0) hd)

/-- `√(d + e v)/(√(f + g v) √(a + b v + c v²))`, whose integral has the parameter
`n = e Q/(g P)`.  `R` and `2 b - R` are the roots of `z² - 2 b z + 4 a c`. -/
theorem linearPi_complex {t a b c d e f g R P Q D T n m : ℂ} {S M₁ M₂ : ℂ → ℂ}
    (hRR : R * (2 * b - R) = 4 * a * c) (hP : P = 2 * c * d + -(e * R)) (hQ : Q = 2 * c * f + -(g * R))
    (hT : T = R * f + -(2 * a * g)) (hD : D = e * f + -(d * g)) (hS : ∀ v, S v = a + b * v + c * v ^ 2)
    (c0 : c ≠ 0) (g0 : g ≠ 0) (P0 : P ≠ 0) (Q0 : Q ≠ 0) (D0 : D ≠ 0) (T0 : T ≠ 0)
    (hn : n = e * Q * (P⁻¹ * g⁻¹)) (hm : m = (R * d + -(2 * a * e)) * Q * (P⁻¹ * T⁻¹))
    (h1 : ∀ v, M₁ v = D * (R + 2 * c * v) * ((d + e * v)⁻¹ * Q⁻¹))
    (h2 : ∀ v, M₂ v = D * (2 * a + R * v) * ((d + e * v)⁻¹ * T⁻¹))
    (h : ∀ᶠ v in 𝓝 t, d + e * v ∈ Complex.slitPlane ∧ f + g * v ∈ Complex.slitPlane ∧ S v ∈ Complex.slitPlane ∧
      M₁ v ∈ Complex.slitPlane ∧ M₂ v ∈ Complex.slitPlane ∧ -D * (g * (d + e * v))⁻¹ ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, 1 - (FnC.sqrt P * FnC.sqrt (f + g * v) * ((FnC.sqrt (d + e * v))⁻¹ * (FnC.sqrt Q)⁻¹)) ^ 2 ∈
      Complex.slitPlane) ∧
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n
      (FnC.arcsin (FnC.sqrt P * FnC.sqrt (f + g * v) * ((FnC.sqrt (d + e * v))⁻¹ * (FnC.sqrt Q)⁻¹))) m) ∧
    HasDerivAt (fun v => 2 * FnC.sqrt Q * (g * FnC.sqrt P)⁻¹ * (d + e * v) * (FnC.sqrt (S v))⁻¹ *
        (FnC.sqrt (M₁ v) * FnC.sqrt (M₂ v)) * complexEllipticPi n
          (FnC.arcsin (FnC.sqrt P * FnC.sqrt (f + g * v) * ((FnC.sqrt (d + e * v))⁻¹ * (FnC.sqrt Q)⁻¹))) m)
      (FnC.sqrt (d + e * t) * ((FnC.sqrt (S t))⁻¹ * (FnC.sqrt (f + g * t))⁻¹)) t := by
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have ne : ∀ u : ℂ, u ≠ 0 → FnC.sqrt u ≠ 0 := fun u hu h0 => hu (by rw [← sq u, h0]; ring)
  have hW : ∀ v, (FnC.sqrt P * FnC.sqrt (f + g * v) * ((FnC.sqrt (d + e * v))⁻¹ * (FnC.sqrt Q)⁻¹)) ^ 2 =
      P * (f + g * v) * ((d + e * v)⁻¹ * Q⁻¹) := fun v => by simp only [mul_pow, inv_pow, sq]
  have h0 := h.self_of_nhds
  have l0 := Complex.slitPlane_ne_zero h0.1
  have f0 := Complex.slitPlane_ne_zero h0.2.1
  have s0 := Complex.slitPlane_ne_zero h0.2.2.1
  have dl : ∀ α β : ℂ, HasDerivAt (fun v => α + β * v) β t := fun α β => by
    simpa using ((hasDerivAt_id' t).const_mul β).const_add α
  have dS : DifferentiableAt ℂ S t := by rw [funext hS]; fun_prop
  have dL := complexSqrt_differentiable (u := fun v => d + e * v) h0.1 (dl d e).differentiableAt
  have dF := complexSqrt_differentiable (u := fun v => f + g * v) h0.2.1 (dl f g).differentiableAt
  have hW' : HasDerivAt (fun v => P * (f + g * v) * ((d + e * v)⁻¹ * Q⁻¹))
      (-(P * D) * (Q * (d + e * t) ^ 2)⁻¹) t :=
    (((dl f g).const_mul P).fun_mul (((dl d e).fun_inv l0).mul_const Q⁻¹)).congr_deriv (by
      rw [hD]; field_simp; ring)
  have hM : ∀ᶠ v in 𝓝 t, M₁ v = 1 - P * (f + g * v) * ((d + e * v)⁻¹ * Q⁻¹) := h.mono fun v hv => by
    have : d + e * v ≠ 0 := Complex.slitPlane_ne_zero hv.1
    have e1 : D * (R + 2 * c * v) + P * (f + g * v) = Q * (d + e * v) := by rw [hD, hP, hQ]; ring
    rw [h1]
    linear_combination (d + e * v)⁻¹ * Q⁻¹ * e1 + Q * Q⁻¹ * mul_inv_cancel₀ this + mul_inv_cancel₀ Q0
  obtain ⟨p1, p2⟩ := rootsPi_complex (n := n) (m := m) (M₁ := M₁) (M₂ := M₂)
    (P := fun v => 2 * FnC.sqrt Q * (g * FnC.sqrt P)⁻¹ * (d + e * v) * (FnC.sqrt (S v))⁻¹)
    (C := 8 * R * D ^ 2 * (g ^ 2 * P * T)⁻¹)
    (((dl d e).differentiableAt.const_mul _).fun_mul ((complexSqrt_differentiable h0.2.2.1 dS).fun_inv (ne _ s0)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ne _ Q0)) (inv_ne_zero (mul_ne_zero g0 (ne _ P0)))) l0)
      (inv_ne_zero (ne _ s0)))
    ((dF.const_mul _).fun_mul ((dL.fun_inv (ne _ l0)).mul_const _)) hW hW'
    (mul_ne_zero (mul_ne_zero (ne _ P0) (ne _ f0)) (mul_ne_zero (inv_ne_zero (ne _ l0)) (inv_ne_zero (ne _ Q0)))) (by
      filter_upwards [h, hM] with v hv hv1
      have : d + e * v ≠ 0 := Complex.slitPlane_ne_zero hv.1
      have hs : S v ≠ 0 := Complex.slitPlane_ne_zero hv.2.2.1
      refine ⟨hv.2.2.2.1, hv.2.2.2.2.1, ?_, hv1, ?_, ?_⟩
      · convert hv.2.2.2.2.2 using 1
        rw [hn, hD]; field_simp; ring
      · have e1 : D * (2 * a + R * v) + (R * d + -(2 * a * e)) * (f + g * v) = T * (d + e * v) := by rw [hD, hT]; ring
        have e2 : m * (P * (f + g * v) * ((d + e * v)⁻¹ * Q⁻¹)) =
            (R * d + -(2 * a * e)) * (f + g * v) * ((d + e * v)⁻¹ * T⁻¹) := by rw [hm]; field_simp
        rw [h2, e2]
        linear_combination (d + e * v)⁻¹ * T⁻¹ * e1 + T * T⁻¹ * mul_inv_cancel₀ this + mul_inv_cancel₀ T0
      · simp only [mul_pow, inv_pow, sq, h1, h2]
        have : (R + 2 * c * v) * (2 * a + R * v) = 2 * R * S v := by rw [hS]; linear_combination -v * hRR
        field_simp
        linear_combination 4 * this)
  refine ⟨h.and hM |>.mono fun v hv => by rw [hW, ← hv.2]; exact hv.1.2.2.2.1, p1, p2.congr_deriv ?_⟩
  have e1 : 1 - n * (P * (f + g * t) * ((d + e * t)⁻¹ * Q⁻¹)) = -D * (g * (d + e * t))⁻¹ := by
    rw [hn, hD]; field_simp; ring
  rw [e1]
  have a1 := sq P; have a2 := sq Q; have a3 := sq (d + e * t)
  have b1 := ne _ P0; have b2 := ne _ Q0; have b3 := ne _ l0; have b4 := ne _ f0; have b5 := ne _ s0
  field_simp
  rw [a1, a2]
  ring

end OSR.Toolkit
