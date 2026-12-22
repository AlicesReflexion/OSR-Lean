module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section

/-!
# Linear combinations of integrals: hyperbolic functions, exponentials, and logarithms

* `Laws.sinh_add`, `Laws.cosh_add`, `Laws.exp_int_mul`: sums and integer multiples of arguments.
* `FunLaws`: `NearLaws` with the values of the inverse functions; `FunLaws.exp_arcsinh`,
  `FunLaws.exp_arccosh`, and `FunLaws.exp_arctanh` are exponentials of their integer multiples.
* `LnNeLaws`: over `ℂ`, `ln u` is defined for every `u ≠ 0`.
* `LnLaws`: over `ℝ`, every power of `u` is defined where `ln u` is, and is `exp (p ln u)`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem Laws.sinh_add [CharZero 𝕜] (L : Laws I P) (u v : 𝕜) : I.fn .sinh (u + v) =
    I.fn .sinh u * I.fn .cosh v + I.fn .cosh u * I.fn .sinh v := by
  have e1 := L.fn.exp_ne u
  have e2 := L.fn.exp_ne v
  simp only [L.fn.cosh_exp, L.fn.sinh_exp, L.fn.exp_add]
  field_simp
  ring

theorem Laws.cosh_add [CharZero 𝕜] (L : Laws I P) (u v : 𝕜) : I.fn .cosh (u + v) =
    I.fn .cosh u * I.fn .cosh v + I.fn .sinh u * I.fn .sinh v := by
  have e1 := L.fn.exp_ne u
  have e2 := L.fn.exp_ne v
  simp only [L.fn.cosh_exp, L.fn.sinh_exp, L.fn.exp_add]
  field_simp
  ring

theorem Laws.exp_int_mul (L : Laws I P) (k : ℤ) (u : 𝕜) : I.exp (k * u) = I.exp u ^ k := by
  have h0 : I.exp (0 : 𝕜) = 1 := by
    have h := L.fn.exp_add 0 0
    rw [add_zero] at h
    exact (mul_left_cancel₀ (L.fn.exp_ne 0) (by rw [← h, mul_one])).symm
  have hn : ∀ n : ℕ, I.exp (n * u) = I.exp u ^ n := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, L.fn.exp_add, ih, pow_succ]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hn n
  · rw [Int.cast_neg, neg_mul, L.fn.exp_neg, zpow_neg]
    simpa using hn n

/-- `NearLaws`, with the values of the inverse functions. -/
structure FunLaws (I : Interp 𝕜) (P : PowerExt I) : Prop extends NearLaws I P where
  inv : InvValues I
  inverse : InvCalc I
  cosh : CoshValues I
  root_arccosh : ∀ u, I.fnDefined .arccosh u →
    I.rootDefined (-1 + u) 2 ∧ I.rootDefined (1 + u) 2 ∧ 1 + u ≠ 0
  exp_ln : ∀ u, I.lnDefined u → I.exp (I.ln u) = u
  arctanh_pow : ∀ u p, I.fnDefined .arctanh u → P.powDefined (1 + u) p ∧ P.powDefined (1 + -u) p
  pow_exp : ∀ u p, P.powDefined u p → I.lnDefined u → P.pow u p = I.exp (p * I.ln u)
  ln_of_pos : ∀ u, I.lt 0 u → I.lnDefined u
  /-- A base whose power with a nonconstant linear exponent is defined near a point. -/
  base : ∀ F u v t : 𝕜, v ≠ 0 → (∀ᶠ y in 𝓝 t, P.powDefined F (u + v * y)) →
    I.lnDefined F ∧ ∀ p, P.powDefined F p ∧ P.pow F p = I.exp (I.ln F * p)

theorem FunLaws.real : FunLaws Interp.real PowerExt.real :=
  ⟨NearLaws.real, InvValues.real, InvCalc.real, CoshValues.real, CoshCalc.real.root,
    fun _ h => Real.exp_log h,
    fun _ _ h => ⟨.inl (InvValues.real.arctanh_ln _ h).1,
      .inl (InvValues.real.arctanh_ln _ h).2.1⟩,
    fun u p _ h => (Real.rpow_def_of_pos h p).trans (congrArg Real.exp (mul_comm _ _)),
    fun _ h => h, fun F u v t hv h => (ExpBase.real Interp.real.ext).of_deriv
      (((hasDerivAt_id t).const_mul v).const_add u) (by rwa [mul_one]) h⟩

theorem FunLaws.complex : FunLaws Interp.complex PowerExt.complex :=
  ⟨NearLaws.complex, InvValues.complex, InvCalc.complex, CoshValues.complex,
    CoshCalc.complex.root, fun _ h => Complex.exp_log h,
    fun _ _ h => ⟨.inl h.1, .inl (by rw [← sub_eq_add_neg]; exact h.2)⟩,
    fun u p _ h => (Complex.cpow_def_of_ne_zero h p).trans (congrArg Complex.exp (mul_comm _ _)),
    fun u h => (NearLaws.complex.root_of_pos u h).2, fun F u v t hv h =>
      (ExpBase.complex Interp.complex.ext).of_deriv
        (((hasDerivAt_id t).const_mul v).const_add u) (by rwa [mul_one]) h⟩

theorem FunLaws.realWith (E : Ext ℝ) : FunLaws (Interp.real.withExt E) (PowerExt.realWith E) :=
  let L := FunLaws.real
  let V := L.inv
  let C := L.inverse
  ⟨NearLaws.realWith E, ⟨V.sin_arcsin, V.cos_arcsin, V.cos_arccos, V.sin_arccos, V.sinh_arcsinh,
    V.cosh_arcsinh, V.arctanh_ln⟩, ⟨C.root_sq, C.root, C.root_nhds, C.arctanh_ne, C.arctanh,
    C.arctanh_nhds, C.arcsinh_root, C.arcsinh, C.arcsinh_nhds, C.arccos_iff, C.arcsin_root,
    C.arcsin, C.arccos, C.arcsin_nhds, C.arcsin_ne⟩, ⟨L.cosh.cosh_arccosh, L.cosh.sinh_arccosh⟩,
    L.root_arccosh, L.exp_ln, L.arctanh_pow, L.pow_exp,
    L.ln_of_pos, L.base⟩

theorem FunLaws.complexWith (E : Ext ℂ) :
    FunLaws (Interp.complex.withExt E) (PowerExt.complexWith E) :=
  let L := FunLaws.complex
  let V := L.inv
  let C := L.inverse
  ⟨NearLaws.complexWith E, ⟨V.sin_arcsin, V.cos_arcsin, V.cos_arccos, V.sin_arccos, V.sinh_arcsinh,
    V.cosh_arcsinh, V.arctanh_ln⟩, ⟨C.root_sq, C.root, C.root_nhds, C.arctanh_ne, C.arctanh,
    C.arctanh_nhds, C.arcsinh_root, C.arcsinh, C.arcsinh_nhds, C.arccos_iff, C.arcsin_root,
    C.arcsin, C.arccos, C.arcsin_nhds, C.arcsin_ne⟩, ⟨L.cosh.cosh_arccosh, L.cosh.sinh_arccosh⟩,
    L.root_arccosh, L.exp_ln, L.arctanh_pow, L.pow_exp,
    L.ln_of_pos, L.base⟩

theorem Laws.exp_eq_sinh_add_cosh [CharZero 𝕜] (L : Laws I P) (u : 𝕜) :
    I.exp u = I.fn .sinh u + I.fn .cosh u := by
  rw [L.fn.cosh_exp, L.fn.sinh_exp]
  generalize (I.exp u)⁻¹ = v
  ring

/-- The exponential of an integer multiple of `arcsinh u`. -/
theorem FunLaws.exp_arcsinh [CharZero 𝕜] (L : FunLaws I P) (k : ℤ) {u : 𝕜}
    (h : I.fnDefined .arcsinh u) : I.rootDefined (1 + u ^ 2) 2 ∧
      u + I.root (1 + u ^ 2) 2 ≠ 0 ∧
        I.exp (k * I.fn .arcsinh u) = (u + I.root (1 + u ^ 2) 2) ^ k := by
  have h1 := L.exp_eq_sinh_add_cosh (I.fn .arcsinh u)
  rw [L.inv.sinh_arcsinh u h, L.inv.cosh_arcsinh u h] at h1
  exact ⟨(L.inverse.arcsinh_root u h).1, h1 ▸ L.fn.exp_ne _, by rw [L.exp_int_mul, h1]⟩

/-- The exponential of an integer multiple of `arccosh u`. -/
theorem FunLaws.exp_arccosh [CharZero 𝕜] (L : FunLaws I P) (k : ℤ) {u : 𝕜}
    (h : I.fnDefined .arccosh u) : I.rootDefined (-1 + u) 2 ∧ I.rootDefined (1 + u) 2 ∧
      u + I.root (-1 + u) 2 * I.root (1 + u) 2 ≠ 0 ∧
        I.exp (k * I.fn .arccosh u) = (u + I.root (-1 + u) 2 * I.root (1 + u) 2) ^ k := by
  have h1 := L.exp_eq_sinh_add_cosh (I.fn .arccosh u)
  rw [L.cosh.sinh_arccosh u h, L.cosh.cosh_arccosh u h, add_comm] at h1
  obtain ⟨h2, h3, -⟩ := L.root_arccosh u h
  exact ⟨h2, h3, h1 ▸ L.fn.exp_ne _, by rw [L.exp_int_mul, h1]⟩

/-- The exponential of an even multiple of `arctanh u`. -/
theorem FunLaws.exp_arctanh [CharZero 𝕜] (L : FunLaws I P) (k : ℤ) {u : 𝕜}
    (h : I.fnDefined .arctanh u) : 1 + u ≠ 0 ∧ 1 + -u ≠ 0 ∧
      I.exp (2 * k * I.fn .arctanh u) = ((1 + u) * (1 + -u)⁻¹) ^ k := by
  obtain ⟨h1, h2, h3⟩ := L.inv.arctanh_ln u h
  have e1 := L.exp_ln _ h1
  have e2 := L.exp_ln _ h2
  refine ⟨e1 ▸ L.fn.exp_ne _, e2 ▸ L.fn.exp_ne _, ?_⟩
  rw [h3, show 2 * (k : 𝕜) * (2⁻¹ * I.ln (1 + u) + -(2⁻¹ * I.ln (1 + -u))) =
    k * (I.ln (1 + u) + -I.ln (1 + -u)) by field_simp, L.exp_int_mul, L.fn.exp_add, L.fn.exp_neg,
    e1, e2]

/-- The exponential of a multiple of `arctanh u`. -/
theorem FunLaws.exp_arctanh_half [CharZero 𝕜] (L : FunLaws I P) (n : 𝕜) {u : 𝕜}
    (h : I.fnDefined .arctanh u) : P.powDefined (1 + u) (n * 2⁻¹) ∧
      P.powDefined (1 + -u) (n * 2⁻¹) ∧ P.pow (1 + -u) (n * 2⁻¹) ≠ 0 ∧
        I.exp (n * I.fn .arctanh u) =
          P.pow (1 + u) (n * 2⁻¹) * (P.pow (1 + -u) (n * 2⁻¹))⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := L.inv.arctanh_ln u h
  obtain ⟨d1, d2⟩ := L.arctanh_pow u (n * 2⁻¹) h
  refine ⟨d1, d2, L.pow_ne d2, ?_⟩
  rw [L.pow_exp _ _ d1 h1, L.pow_exp _ _ d2 h2, ← L.fn.exp_neg, ← L.fn.exp_add, h3]
  exact congrArg I.exp (by ring)

/-- Over `ℂ`, `ln u` is defined for every `u ≠ 0`. -/
structure LnNeLaws (I : Interp 𝕜) (P : PowerExt I) : Prop extends FunLaws I P where
  ln_defined : ∀ u, u ≠ 0 → I.lnDefined u

theorem LnNeLaws.complex : LnNeLaws Interp.complex PowerExt.complex :=
  ⟨FunLaws.complex, fun _ h => h⟩

theorem LnNeLaws.complexWith (E : Ext ℂ) :
    LnNeLaws (Interp.complex.withExt E) (PowerExt.complexWith E) :=
  ⟨FunLaws.complexWith E, LnNeLaws.complex.ln_defined⟩

/-- Over `ℝ`, every power of `u` is defined where `ln u` is, and exponentials and squares are
positive. -/
structure LnLaws (I : Interp 𝕜) (P : PowerExt I) : Prop extends FunLaws I P where
  ln_pow : ∀ u p, I.lnDefined u → P.powDefined u p
  exp_pos : ∀ u, I.lt 0 (I.exp u)
  one_add_pos : ∀ u, I.lt 0 u → I.lt 0 (1 + u)
  mul_self_pos : ∀ u, u ≠ 0 → I.lt 0 (u * u)

theorem LnLaws.real : LnLaws Interp.real PowerExt.real :=
  ⟨FunLaws.real, fun _ _ h => .inl h, Real.exp_pos, fun _ => add_pos one_pos,
    fun _ h => _root_.mul_self_pos.2 h⟩

theorem LnLaws.realWith (E : Ext ℝ) : LnLaws (Interp.real.withExt E) (PowerExt.realWith E) :=
  ⟨FunLaws.realWith E, LnLaws.real.ln_pow, LnLaws.real.exp_pos, LnLaws.real.one_add_pos,
    LnLaws.real.mul_self_pos⟩

/-- Where `ln u` is defined, a power of `u` is an exponential. -/
theorem LnLaws.exp_ln_mul (L : LnLaws I P) {u : 𝕜} (p : 𝕜) (h : I.lnDefined u) :
    P.powDefined u p ∧ P.pow u p = I.exp (p * I.ln u) :=
  ⟨L.ln_pow u p h, L.pow_exp u p (L.ln_pow u p h) h⟩

end OSR.Toolkit
