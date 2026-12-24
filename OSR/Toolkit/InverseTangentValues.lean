module

public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.InverseTangentSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalQuadratic
public import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # The sine and cosine of an inverse tangent

`cos (arctan u) = 1/√(1 + u²)` and `sin (arctan u) = u/√(1 + u²)`, over ℝ and off the branch cut of
`arctan` over ℂ.  With them the substitution `y = arctan(c x)` turns `d + c² d x²` into a power of
`cos y`. -/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- The values of the trigonometric functions at an inverse tangent. -/
structure ArctanValues {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) : Prop extends ArctanCalc I where
  root : ∀ u, I.arctanDefined u → I.rootDefined (1 + u ^ 2) 2
  cos : ∀ u, I.arctanDefined u → I.cos (I.arctan u) = (I.root (1 + u ^ 2) 2)⁻¹
  sin : ∀ u, I.arctanDefined u → I.sin (I.arctan u) = u * (I.root (1 + u ^ 2) 2)⁻¹

theorem ArctanValues.realWith (E : Ext ℝ) : ArctanValues (Interp.real.withExt E) where
  toArctanCalc := ArctanCalc.realWith E
  root u _ := (rootOK_real.2 (by positivity : (0 : ℝ) < 1 + u ^ 2)).1
  cos u _ := by
    change Real.cos (Real.arctan u) = (Real.sqrt (1 + u ^ 2))⁻¹
    rw [Real.cos_arctan, one_div]
  sin u _ := by
    change Real.sin (Real.arctan u) = u * (Real.sqrt (1 + u ^ 2))⁻¹
    rw [Real.sin_arctan, div_eq_mul_inv]

theorem re_cos_arctan_nonneg (z : ℂ) : 0 ≤ (Complex.cos (Complex.arctan z)).re := by
  have h : (Complex.arctan z).re = (Complex.log ((1 + z * Complex.I) / (1 - z * Complex.I))).im / 2 := by
    simp only [Complex.arctan]
    rw [show -Complex.I / 2 * Complex.log ((1 + z * Complex.I) / (1 - z * Complex.I)) =
      (-Complex.I * Complex.log ((1 + z * Complex.I) / (1 - z * Complex.I))) / (2 : ℝ) by push_cast; ring,
      Complex.div_ofReal_re]
    simp
  rw [Complex.cos_eq, Complex.sub_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh, Complex.ofReal_re, Complex.ofReal_im]
  have h1 := Complex.neg_pi_lt_log_im ((1 + z * Complex.I) / (1 - z * Complex.I))
  have h2 := Complex.log_im_le_pi ((1 + z * Complex.I) / (1 - z * Complex.I))
  have h3 : 0 ≤ Real.cos (Complex.arctan z).re :=
    Real.cos_nonneg_of_mem_Icc ⟨by rw [h]; linarith, by rw [h]; linarith⟩
  have h4 := (Real.cosh_pos (Complex.arctan z).im).le
  have h5 := mul_nonneg h3 h4
  simpa using h5

theorem ArctanValues.offLog (E : Ext ℂ) : ArctanValues (offLog E) := by
  have L := Laws.offLog E
  have hr : ∀ u, (Toolkit.offLog E).arctanDefined u → RootOK (Toolkit.offLog E) (1 + u ^ 2) := fun u h =>
    (rootOK_complex (E := E)).2 h
  have hc : ∀ u, (Toolkit.offLog E).arctanDefined u → (Toolkit.offLog E).cos ((Toolkit.offLog E).arctan u) =
      ((Toolkit.offLog E).root (1 + u ^ 2) 2)⁻¹ := by
    intro u h
    have h1 := (CosArctan.offLog E).cos u h
    have h2 := L.root_sq _ (hr u h).1
    have h3 : 0 < ((Toolkit.offLog E).root (1 + u ^ 2) 2).re := by
      change 0 < (FnC.sqrt (1 + u ^ 2)).re
      exact complexSqrt_re h
    have h4 : 0 ≤ ((Toolkit.offLog E).cos ((Toolkit.offLog E).arctan u)).re := re_cos_arctan_nonneg u
    generalize (Toolkit.offLog E).cos ((Toolkit.offLog E).arctan u) = k at *
    generalize (Toolkit.offLog E).root (1 + u ^ 2) 2 = s at *
    have h5 : (k * s - 1) * (k * s + 1) = 0 := by linear_combination k ^ 2 * h2 + h1
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact eq_inv_of_mul_eq_one_left (by linear_combination h6)
    · exfalso
      have h7 : k * s = -1 := by linear_combination h6
      have h8 : k * (Complex.normSq s : ℂ) = -(starRingEnd ℂ) s := by
        rw [Complex.normSq_eq_conj_mul_self]
        linear_combination (starRingEnd ℂ) s * h7
      have h9 := congrArg Complex.re h8
      rw [Complex.re_mul_ofReal, Complex.neg_re, Complex.conj_re] at h9
      have := mul_nonneg h4 (Complex.normSq_nonneg s)
      linarith
  refine { toArctanCalc := ArctanCalc.offLog E, root := fun u h => (hr u h).1, cos := hc, sin := fun u h => ?_ }
  have h0 := (ArctanCalc.offLog E).ne u h
  have h3 := Complex.tan_arctan (z := u) (fun h => h0 (by rw [h, Complex.I_sq]; ring))
    (fun h => h0 (by rw [h, neg_sq, Complex.I_sq]; ring))
  have h4 : (Toolkit.offLog E).cos ((Toolkit.offLog E).arctan u) ≠ 0 := by
    rw [hc u h]
    exact inv_ne_zero (L.root_ne (hr u h).1 (hr u h).2)
  rw [Complex.tan_eq_sin_div_cos] at h3
  rw [← hc u h]
  exact (div_eq_iff (show Complex.cos (Complex.arctan u) ≠ 0 from h4)).1 h3

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `z^q = (√z)^(2 q)` for an integer or half-integer `q`. -/
theorem Laws.pow_int_or_half (L : Laws I P) {z q : 𝕜} {M : ℤ} (hq : 2 * q = M) (hz : RootOK I z) :
    P.powDefined z q ∧ P.pow z q = I.root z 2 ^ M := by
  have r0 : I.root z 2 ≠ 0 := L.root_ne hz.1 hz.2
  refine ⟨L.root_pow _ _ hz.1 hz.2, ?_⟩
  have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
  rcases Int.even_or_odd' M with ⟨j, rfl | rfl⟩
  · have h : q = j := by
      push_cast at hq
      linear_combination 2⁻¹ * hq + (j - q) * h2
    rw [h, L.pow.pow_int, zpow_mul, zpow_ofNat, L.root_sq _ hz.1]
  · have h : q = j + 2⁻¹ := by
      push_cast at hq
      linear_combination 2⁻¹ * hq + (j - q) * h2
    rw [(L.pow_int_half h hz).2.2, zpow_add₀ r0, zpow_mul, zpow_ofNat, L.root_sq _ hz.1, zpow_one]

/-- `x √((1 + c² x²)/(c² x²)) / √(d + e x²)` is locally constant for `e = c² d`. -/
theorem Laws.reciprocal_ratio (L : Laws I P) {c d e t : 𝕜} (c0 : c ≠ 0) (t0 : t ≠ 0)
    (h1 : RootOK I ((1 + c ^ 2 * t ^ 2) * (c ^ 2 * t ^ 2)⁻¹)) (h2 : RootOK I (d + e * t ^ 2)) (he : e = c ^ 2 * d) :
    HasDerivAt (fun v => v * I.root ((1 + c ^ 2 * v ^ 2) * (c ^ 2 * v ^ 2)⁻¹) 2 * (I.root (d + e * v ^ 2) 2)⁻¹) 0 t := by
  have n0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul h1.2
  have hs : HasDerivAt (fun v => c ^ 2 * v ^ 2) (c ^ 2 * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (c ^ 2)
  have s1 : SlopeAt (fun v => 1 + c ^ 2 * v ^ 2) (c ^ 2 * (2 * t) * (1 + c ^ 2 * t ^ 2)⁻¹) t :=
    ⟨n0, (hs.const_add 1).congr_deriv (by field_simp)⟩
  have s2 : SlopeAt (fun v => c ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0), hs.congr_deriv (by field_simp)⟩
  have s3 : SlopeAt (fun v => d + e * v ^ 2) (c ^ 2 * (2 * t) * (1 + c ^ 2 * t ^ 2)⁻¹) t := by
    refine ⟨h2.2, (((hasDerivAt_pow 2 t).const_mul e).const_add d).congr_deriv ?_⟩
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [he]
    field_simp
  exact (((slope_id t0).mul ((s1.mul s2.inv).root L h1.1)).mul (s3.root L h2.1).inv).deriv_zero (by
    field_simp
    ring)
end

/-- A rule proved off some branch cuts holds without leaving them out, if the integrand has no value
there. -/
theorem antiderivSubstHoldsF_uncut {E : Ext ℂ} {x : String} {cs : List Cond} {F G : Expr} {es : List Expr}
    {ints subs : List (String × Expr)}
    (hd : ∀ env v, (∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) →
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) F →
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) (cutAway F es))
    (h : AntiderivSubstHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) x cs (cutAway F es) G ints subs) :
    AntiderivSubstHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F G ints subs := by
  intro env hc t ht
  obtain ⟨h1, h2⟩ := h env hc t (ht.mono fun v hv => hd env v hc hv)
  exact ⟨h1, fun Φ hΦ => by simpa only [evalF_cutAway] using h2 Φ hΦ⟩

theorem powDefined_scale_offLog {E : Ext ℂ} (d u p : ℂ) (hd : (offLog E).lt 0 d)
    (h : (offLogPower E).powDefined u p) : (offLogPower E).powDefined (d * u) p :=
  powDefined_scale_complex (E := E) d u p hd h

end OSR.Toolkit
