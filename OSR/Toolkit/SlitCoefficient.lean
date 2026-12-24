module

public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.SlitRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Square roots of a coefficient that need not be positive

A result with `√b`, `√(2 b)`, or `√(π/b)` has a value over ℂ for every `b` that is not a negative real
number.  `RadicandCalc` has what the proofs need of such a `b`: the square root splits off a positive
factor, and `1/b` is again a radicand.  `RadicandCalc.erf_pair` is `HalfCalc.erf_pair` for these `b`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The laws of the square root of a number other than 0 that has one. -/
structure RadicandCalc (I : Interp 𝕜) (P : PowerExt I) : Prop where
  roots : EllipticRoot I P
  pos : PosCalc I
  inv : ∀ u, RootOK I u → RootOK I u⁻¹

namespace RadicandCalc

theorem real (E : Ext ℝ) : RadicandCalc (Interp.real.withExt E) (PowerExt.realWith E) where
  roots := .real E
  pos := .real E
  inv u h := (EllipticRoot.real E).pos _ (by
    have h1 : 0 ≤ u := h.1.2
    exact inv_pos.2 (lt_of_le_of_ne h1 (Ne.symm h.2)))

theorem complex (E : Ext ℂ) : RadicandCalc (Interp.complex.withExt E) (PowerExt.complexWith E) where
  roots := .complex E
  pos := .complex E
  inv u h := ((SlitCalc.complex E).inv u h).1

variable {b : 𝕜}

/-- The condition that `√b` is not 0, for `b ≠ 0`. -/
theorem root (S : RadicandCalc I P) (h : RootOK I b) : I.rootDefined b 2 ∧ I.root b 2 ≠ 0 :=
  ⟨h.1, h.ne S.roots⟩

theorem mul (S : RadicandCalc I P) {c : 𝕜} (hc : I.lt 0 c) (h : RootOK I b) :
    RootOK I (c * b) ∧ I.root (c * b) 2 = I.root c 2 * I.root b 2 := RootOK.mul S.roots S.pos hc h

theorem mul_right (S : RadicandCalc I P) {c : 𝕜} (hc : I.lt 0 c) (h : RootOK I b) :
    RootOK I (b * c) := mul_comm c b ▸ (S.mul hc h).1

theorem power (S : RadicandCalc I P) (h : RootOK I b) (p : 𝕜) : P.powDefined b p :=
  S.roots.defined _ _ h.1 h.2

theorem erf_factor (S : RadicandCalc I P) (C : HalfCalc I P) (hb : RootOK I b) :
    I.root (I.pi * 2⁻¹) 2 * (2 * (I.root I.pi 2)⁻¹ * (I.root (2 * b) 2)⁻¹) = (I.root b 2)⁻¹ := by
  have h1 : I.lt 0 1 := by have := (C.sign.lt_int 0 1).2 (by norm_num); simpa using this
  have h := C.erf_factor h1
  have r2 := (C.root_pos _ C.two_pos).2
  have r1 : I.root 1 2 = 1 := by
    have := C.root_mul 2 1 C.two_pos h1
    rw [mul_one] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right r2
  rw [mul_one, r1, inv_one] at h
  rw [(S.mul C.two_pos hb).2, mul_inv]
  linear_combination (I.root b 2)⁻¹ * h

variable {GE GEi R : 𝕜 → 𝕜} {R' a x t : 𝕜}

/-- The `Erf` and `Erfi` terms, for `R = √(a + b x)`, where `b` need not be positive. -/
theorem erf_pair (S : RadicandCalc I P) (C : HalfCalc I P) (hE : IsErf I GE) (hEi : IsErfi I GEi)
    (hb : RootOK I b) (hR : HasDerivAt R R' t) (hs : R t ^ 2 = a + b * x) :
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GEi (R v * (I.root (2 * b) 2)⁻¹))
      ((I.root b 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) + I.fn .sinh (x * 2⁻¹))) t ∧
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GE (R v * (I.root (2 * b) 2)⁻¹))
      ((I.root b 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) - I.fn .sinh (x * 2⁻¹))) t := by
  have h2 := HalfArc.two_ne C
  have hb0 := hb.2
  have hz : (R t * (I.root (2 * b) 2)⁻¹) ^ 2 = a * (b⁻¹ * 2⁻¹) + x * 2⁻¹ := by
    rw [mul_pow, inv_pow, hs, C.inv.root_sq _ (S.mul C.two_pos hb).1.1,
      mul_inv, mul_comm 2⁻¹, half_arg hb0]
  have d1 := (hEi.comp (hR.mul_const (I.root (2 * b) 2)⁻¹)).const_mul (I.root (I.pi * 2⁻¹) 2 *
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))))
  have d2 := (hE.comp (hR.mul_const (I.root (2 * b) 2)⁻¹)).const_mul (I.root (I.pi * 2⁻¹) 2 *
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))))
  rw [hz, C.fn.exp_add] at d1 d2
  have e1 := C.fn.exp_ne (a * (b⁻¹ * 2⁻¹))
  have e2 := C.fn.exp_ne (x * 2⁻¹)
  have hk := S.erf_factor C hb
  simp only [C.fn.cosh_exp, C.fn.sinh_exp] at d1 d2 ⊢
  generalize I.exp (a * (b⁻¹ * 2⁻¹)) = A at *
  generalize I.exp (x * 2⁻¹) = X at *
  constructor
  · refine d1.congr_deriv ?_
    rw [← hk]; field_simp; ring
  · refine d2.congr_deriv ?_
    rw [← hk]; field_simp; ring

end RadicandCalc

end OSR.Toolkit
