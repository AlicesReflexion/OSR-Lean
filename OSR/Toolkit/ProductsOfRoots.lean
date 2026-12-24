module

public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionBoundaryTerm

@[expose] public section

/-! # Powers of a product of two square roots

The angle of a square root lies in `(-π/2, π/2)`, off the cut. So the angles of two roots have a sum in `(-π, π)`, and a
power of their product is the product of their powers. With `sinh(arccosh u) = √(u - 1) √(u + 1)` this gives every power
of `sinh(arccosh u)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

structure ProductsOfRoots {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) : Prop where
  mul : ∀ u v p, I.rootDefined u 2 → I.rootDefined v 2 → u ≠ 0 → v ≠ 0 →
    P.powDefined (I.root u 2 * I.root v 2) p ∧
      P.pow (I.root u 2 * I.root v 2) p = P.pow (I.root u 2) p * P.pow (I.root v 2) p
  neg_mul_pos : ∀ a b : 𝕜, I.lt 0 a → I.lt b 0 → I.lt 0 (-b) ∧ I.lt 0 (-(a * b))

theorem ProductsOfRoots.realWith (E : Ext ℝ) : ProductsOfRoots (Interp.real.withExt E) (PowerExt.realWith E) where
  neg_mul_pos := ScaleLaws.real.neg_mul_pos
  mul u v p hu hv u0 v0 := by
    have h1 : 0 < √u := Real.sqrt_pos.2 (lt_of_le_of_ne hu.2 (Ne.symm u0))
    have h2 : 0 < √v := Real.sqrt_pos.2 (lt_of_le_of_ne hv.2 (Ne.symm v0))
    exact ⟨.inl (mul_pos h1 h2), Real.mul_rpow h1.le h2.le⟩

theorem ProductsOfRoots.complexWith (E : Ext ℂ) :
    ProductsOfRoots (Interp.complex.withExt E) (PowerExt.complexWith E) where
  neg_mul_pos := ScaleLaws.complex.neg_mul_pos
  mul u v p hu hv u0 v0 := by
    have key : ∀ u : ℂ, u ∈ Complex.slitPlane → 0 < (u ^ (2⁻¹ : ℂ)).re := by
      intro u hu
      have h1 := Complex.neg_pi_lt_arg u
      have h2 := lt_of_le_of_ne (Complex.arg_le_pi u) (Complex.mem_slitPlane_iff_arg.1 hu).1
      have e : (Complex.log u * 2⁻¹).im = Complex.arg u / 2 := by
        rw [← Complex.log_im u]; simp [Complex.mul_im]; ring
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu), Complex.exp_re]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      rw [e]
      constructor <;> linarith
    have k1 := key u (hu.2.resolve_right u0)
    have k2 := key v (hv.2.resolve_right v0)
    have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl k1))
    have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl k2))
    have n1 : u ^ (2⁻¹ : ℂ) ≠ 0 := fun h => by simp [h] at k1
    have n2 : v ^ (2⁻¹ : ℂ) ≠ 0 := fun h => by simp [h] at k2
    have h : Complex.arg (u ^ (2⁻¹ : ℂ)) + Complex.arg (v ^ (2⁻¹ : ℂ)) ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
    refine ⟨.inl ?_, Complex.mul_cpow h p⟩
    change u ^ (2⁻¹ : ℂ) * v ^ (2⁻¹ : ℂ) ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff_arg, Complex.arg_mul n1 n2 h]
    exact ⟨by linarith [a1.2, a2.2], mul_ne_zero n1 n2⟩

/-- `(√u √v)^(2p + 1) = u^p v^p √u √v`. -/
theorem ProductsOfRoots.two_mul_add_one {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (S : ProductsOfRoots I P) (R : PowersOfRoots I P) (L : Laws I P) {u v p r : 𝕜} (h : I.rootDefined u 2)
    (h' : I.rootDefined v 2) (h0 : u ≠ 0) (h0' : v ≠ 0) (hr : r = 2 * p + 1) :
    P.powDefined (I.root u 2 * I.root v 2) r ∧
      P.pow (I.root u 2 * I.root v 2) r = P.pow u p * I.root u 2 * (P.pow v p * I.root v 2) := by
  refine ⟨(S.mul u v r h h' h0 h0').1, ?_⟩
  rw [(S.mul u v r h h' h0 h0').2, (R.two_mul_add_one L h h0 hr).2, (R.two_mul_add_one L h' h0' hr).2]

/-- `√(d Q) = √d √Q` for `d > 0`. -/
theorem root_pos_mul {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {d Q : 𝕜}
    (hd : I.lt 0 d) (h : I.rootDefined (d * Q) 2) (hQ : I.rootDefined Q 2) (Q0 : Q ≠ 0) :
    I.root (d * Q) 2 = I.root d 2 * I.root Q 2 := by
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd
  have h0 := mul_ne_zero d0 Q0
  rw [← L.pow_half _ h0, ← L.pow_half _ d0, ← L.pow_half _ Q0]
  exact (L.alg.mul_base _ _ _ (.inr hd) (L.root_pow _ _ h h0) (L.root_pow _ _ hQ Q0)).2

/-- `√(d₁ + d₁ u) √(d₂ - d₂ u) = √(-d₁ d₂) √(1 + u) √(-1 + u)` for `d₁ > 0` and `d₂ < 0`. -/
theorem split_root_const {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {d₁ d₂ u U V : 𝕜} (h1 : I.lt 0 d₁) (h2 : I.lt 0 (-d₂)) (h3 : I.lt 0 (-(d₁ * d₂))) (hU : I.rootDefined U 2)
    (hV : I.rootDefined V 2) (eU : U = d₁ * (1 + u)) (eV : V = -d₂ * (-1 + u)) (hA : I.rootDefined (1 + u) 2)
    (hB : I.rootDefined (-1 + u) 2) (A0 : 1 + u ≠ 0) (B0 : -1 + u ≠ 0) :
    I.rootDefined (-1 * d₁ * d₂) 2 ∧ I.root (-1 * d₁ * d₂) 2 ≠ 0 ∧
      I.root U 2 * I.root V 2 = I.root (-1 * d₁ * d₂) 2 * (I.root (1 + u) 2 * I.root (-1 + u) 2) := by
  have e : -1 * d₁ * d₂ = d₁ * -d₂ := by ring
  have e' : -(d₁ * d₂) = d₁ * -d₂ := by ring
  rw [e'] at h3
  obtain ⟨k1, k0⟩ := L.root_of_pos _ h3
  obtain ⟨m1, m0⟩ := L.root_of_pos _ h2
  subst eU eV
  refine ⟨e ▸ k1, e ▸ L.root_ne k1 k0, ?_⟩
  rw [e, root_pos_mul L h1 k1 m1 m0, root_pos_mul L h1 hU hA A0, root_pos_mul L h2 hV hB B0]
  ring

end OSR.Toolkit
