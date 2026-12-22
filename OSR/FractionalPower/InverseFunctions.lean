module

public import OSR.FractionalPower.Functions
public import OSR.SymDeriv
public import OSR.Handoff.ReauthRealDerivatives
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-! # Calculus facts about square roots and the inverse functions, for both domains

`InvCalc I` collects the derivatives of the square root and of the inverse trigonometric and
hyperbolic functions of an interpretation, at the points where the functions are differentiable,
together with the facts that take a rule there: near an interior point of its domain a function
is defined, and a function that is defined near a point where its argument moves is
differentiable there. `ArctanCalc I` does the same for `arctan`, over the real domain only, and
`CoshCalc I` for `arccosh`, over the complex domain in `OSR/FractionalPower/ComplexArccosh.lean`. -/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Derivatives and domains of the square root and the inverse functions. -/
structure InvCalc (I : Interp 𝕜) : Prop where
  root_sq : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u
  root : ∀ u, I.rootDefined u 2 → u ≠ 0 →
    HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u
  root_nhds : ∀ u, I.rootDefined u 2 → u ≠ 0 → ∀ᶠ w in 𝓝 u, I.rootDefined w 2
  arctanh_ne : ∀ u, I.fnDefined .arctanh u → 1 - u ^ 2 ≠ 0
  arctanh : ∀ u, I.fnDefined .arctanh u → HasDerivAt (I.fn .arctanh) (1 - u ^ 2)⁻¹ u
  arctanh_nhds : ∀ u, I.fnDefined .arctanh u → ∀ᶠ w in 𝓝 u, I.fnDefined .arctanh w
  arcsinh_root : ∀ u, I.fnDefined .arcsinh u → I.rootDefined (1 + u ^ 2) 2 ∧ 1 + u ^ 2 ≠ 0
  arcsinh : ∀ u, I.fnDefined .arcsinh u →
    HasDerivAt (I.fn .arcsinh) (I.root (1 + u ^ 2) 2)⁻¹ u
  arcsinh_nhds : ∀ u, I.fnDefined .arcsinh u → ∀ᶠ w in 𝓝 u, I.fnDefined .arcsinh w
  arccos_iff : ∀ u, I.fnDefined .arccos u ↔ I.fnDefined .arcsin u
  arcsin_root : ∀ u, I.fnDefined .arcsin u → I.rootDefined (1 - u ^ 2) 2
  arcsin : ∀ u, I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0 →
    HasDerivAt (I.fn .arcsin) (I.root (1 - u ^ 2) 2)⁻¹ u
  arccos : ∀ u, I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0 →
    HasDerivAt (I.fn .arccos) (-(I.root (1 - u ^ 2) 2)⁻¹) u
  arcsin_nhds : ∀ u, I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0 →
    ∀ᶠ w in 𝓝 u, I.fnDefined .arcsin w
  arcsin_ne : ∀ (f : 𝕜 → 𝕜) (f' t : 𝕜), (∀ᶠ w in 𝓝 t, I.fnDefined .arcsin (f w)) →
    HasDerivAt f f' t → f' ≠ 0 → 1 - f t ^ 2 ≠ 0

/-- The derivative and the domain of `arctan`. Over `ℂ` the function is also defined on its
branch cuts, where it has no derivative, so this holds for the real domain only. -/
structure ArctanCalc (I : Interp 𝕜) : Prop where
  ne : ∀ u, I.arctanDefined u → 1 + u ^ 2 ≠ 0
  arctan : ∀ u, I.arctanDefined u → HasDerivAt I.arctan (1 + u ^ 2)⁻¹ u
  nhds : ∀ u, I.arctanDefined u → ∀ᶠ w in 𝓝 u, I.arctanDefined w

/-- The derivative and the domain of `arccosh`. -/
structure CoshCalc (I : Interp 𝕜) : Prop where
  zero : ¬ I.fnDefined .arccosh 0
  root : ∀ u, I.fnDefined .arccosh u → I.rootDefined (-1 + u) 2 ∧ I.rootDefined (1 + u) 2 ∧
    1 + u ≠ 0
  arccosh : ∀ u, I.fnDefined .arccosh u → -1 + u ≠ 0 →
    HasDerivAt (I.fn .arccosh) ((I.root (-1 + u) 2)⁻¹ * (I.root (1 + u) 2)⁻¹) u
  nhds : ∀ u, I.fnDefined .arccosh u → -1 + u ≠ 0 → ∀ᶠ w in 𝓝 u, I.fnDefined .arccosh w
  ne : ∀ (f : 𝕜 → 𝕜) (f' t : 𝕜), (∀ᶠ w in 𝓝 t, I.fnDefined .arccosh (f w)) →
    HasDerivAt f f' t → f' ≠ 0 → -1 + f t ≠ 0

/-- `a + 1` and `2 * a + 1` are not zero for a positive `a`. -/
structure OrdPos (I : Interp 𝕜) : Prop where
  add_one_ne : ∀ a, I.lt 0 a → a + 1 ≠ 0
  odd_ne : ∀ a, I.lt 0 a → 2 * a + 1 ≠ 0

theorem OrdPos.real : OrdPos Interp.real where
  add_one_ne a h := by
    have h : 0 < a := h
    positivity
  odd_ne a h := by
    have h : 0 < a := h
    positivity

theorem OrdPos.complex : OrdPos Interp.complex where
  add_one_ne a h h0 := by
    have h1 : (0 : ℝ) < a.re := h.2.2
    have h2 := congrArg Complex.re h0
    simp at h2
    linarith
  odd_ne a h h0 := by
    have h1 : (0 : ℝ) < a.re := h.2.2
    have h2 := congrArg Complex.re h0
    simp at h2
    linarith

/-- Where a square root is defined and not zero, every power of its radicand is defined. -/
structure RootPow (I : Interp 𝕜) (P : PowerExt I) : Prop where
  defined : ∀ u p, I.rootDefined u 2 → u ≠ 0 → P.powDefined u p

theorem RootPow.real : RootPow Interp.real PowerExt.real where
  defined _ _ h hu := Or.inl (lt_of_le_of_ne h.2 (Ne.symm hu))

theorem RootPow.complex : RootPow Interp.complex PowerExt.complex where
  defined _ _ h hu := Or.inl (h.2.resolve_right hu)

/-- Over `ℝ`, powers and square roots of a product split at a factor that has a square root. -/
structure RootMul (I : Interp 𝕜) (P : PowerExt I) : Prop where
  mul : ∀ d u p, I.rootDefined u 2 → u ≠ 0 → P.powDefined (d * u) p →
    P.powDefined d p ∧ P.pow (d * u) p = P.pow d p * P.pow u p
  root : ∀ d u, I.lt 0 d → I.rootDefined u 2 → I.root (d * u) 2 = I.root d 2 * I.root u 2
  root_pos : ∀ d, I.lt 0 d → I.rootDefined d 2 ∧ I.root d 2 ≠ 0

theorem RootMul.real : RootMul Interp.real PowerExt.real where
  mul d u p h hu hd := by
    have h0 : 0 < u := lt_of_le_of_ne h.2 (Ne.symm hu)
    have h1 := PowerAlg.real.mul_base u d p (Or.inr h0) (by rw [mul_comm]; exact hd)
    rw [mul_comm d u, mul_comm (PowerExt.real.pow d p)]
    refine ⟨?_, (h1 ?_).2⟩ <;>
    · rcases hd with hd | ⟨hd, k, hk⟩
      · exact Or.inl ((pos_iff_pos_of_mul_pos hd).2 h0)
      · exact Or.inr ⟨left_ne_zero_of_mul hd, k, hk⟩
  root d u hd _ := Real.sqrt_mul (le_of_lt hd) u
  root_pos d hd := ⟨⟨(intValue?_eq _ _).2 (by norm_num), le_of_lt hd⟩, (Real.sqrt_pos.2 hd).ne'⟩

theorem RootMul.mul2 {I : Interp 𝕜} {P : PowerExt I} (rm : RootMul I P) (d u v p : 𝕜)
    (hu : I.rootDefined u 2) (hu0 : u ≠ 0) (hv : I.rootDefined v 2) (hv0 : v ≠ 0)
    (h : P.powDefined (d * (u * v)) p) : P.powDefined d p ∧
      P.pow (d * (u * v)) p = P.pow d p * (P.pow u p * P.pow v p) := by
  rw [← mul_assoc] at h ⊢
  have h1 := rm.mul _ _ _ hv hv0 h
  have h2 := rm.mul _ _ _ hu hu0 h1.1
  exact ⟨h2.1, by rw [h1.2, h2.2, mul_assoc]⟩

/-- The trigonometric and hyperbolic functions at values of their inverse functions. -/
structure InvValues (I : Interp 𝕜) : Prop where
  sin_arcsin : ∀ u, I.fnDefined .arcsin u → I.sin (I.fn .arcsin u) = u
  cos_arcsin : ∀ u, I.fnDefined .arcsin u → I.cos (I.fn .arcsin u) = I.root (1 - u ^ 2) 2
  cos_arccos : ∀ u, I.fnDefined .arccos u → I.cos (I.fn .arccos u) = u
  sin_arccos : ∀ u, I.fnDefined .arccos u → I.sin (I.fn .arccos u) = I.root (1 - u ^ 2) 2
  sinh_arcsinh : ∀ u, I.fnDefined .arcsinh u → I.fn .sinh (I.fn .arcsinh u) = u
  cosh_arcsinh : ∀ u, I.fnDefined .arcsinh u →
    I.fn .cosh (I.fn .arcsinh u) = I.root (1 + u ^ 2) 2
  arctanh_ln : ∀ u, I.fnDefined .arctanh u → I.lnDefined (1 + u) ∧ I.lnDefined (1 + -u) ∧
    I.fn .arctanh u = 2⁻¹ * I.ln (1 + u) + -(2⁻¹ * I.ln (1 + -u))

/-- The hyperbolic functions at values of `arccosh`. -/
structure CoshValues (I : Interp 𝕜) : Prop where
  cosh_arccosh : ∀ u, I.fnDefined .arccosh u → I.fn .cosh (I.fn .arccosh u) = u
  sinh_arccosh : ∀ u, I.fnDefined .arccosh u →
    I.fn .sinh (I.fn .arccosh u) = I.root (-1 + u) 2 * I.root (1 + u) 2

section
variable {I : Interp 𝕜} {t : 𝕜}

/-- A square root that is not zero has a radicand that is not zero. -/
theorem InvCalc.radicand_ne (ic : InvCalc I) {r : 𝕜} (h : I.rootDefined r 2)
    (hs : I.root r 2 ≠ 0) : r ≠ 0 := by
  rw [← ic.root_sq r h]
  exact pow_ne_zero 2 hs

/-- The root of a radicand that is not zero is not zero. -/
theorem InvCalc.root_ne (ic : InvCalc I) {r : 𝕜} (h : I.rootDefined r 2) (hr : r ≠ 0) :
    I.root r 2 ≠ 0 := fun h0 => hr (by rw [← ic.root_sq r h, h0]; ring)

theorem InvCalc.arcsin_at (ic : InvCalc I) {u r : 𝕜} (h : I.fnDefined .arcsin u)
    (hs : I.root r 2 ≠ 0) (hr : 1 - u ^ 2 = r) :
    HasDerivAt (I.fn .arcsin) (I.root r 2)⁻¹ u := by
  subst hr
  exact ic.arcsin u h (ic.radicand_ne (ic.arcsin_root u h) hs)

theorem InvCalc.arccos_at (ic : InvCalc I) {u r : 𝕜} (h : I.fnDefined .arccos u)
    (hs : I.root r 2 ≠ 0) (hr : 1 - u ^ 2 = r) :
    HasDerivAt (I.fn .arccos) (-(I.root r 2)⁻¹) u := by
  subst hr
  have h := (ic.arccos_iff u).1 h
  exact ic.arccos u h (ic.radicand_ne (ic.arcsin_root u h) hs)

theorem InvCalc.arctanh_at (ic : InvCalc I) (u : 𝕜) (h : I.fnDefined .arctanh u) :
    HasDerivAt (I.fn .arctanh) (1 + -u ^ 2)⁻¹ u := by
  rw [← sub_eq_add_neg]
  exact ic.arctanh u h

theorem InvCalc.arcsinh_at (ic : InvCalc I) {u r : 𝕜} (h : I.fnDefined .arcsinh u)
    (hr : 1 + u ^ 2 = r) : HasDerivAt (I.fn .arcsinh) (I.root r 2)⁻¹ u := by
  subst hr
  exact ic.arcsinh u h

/-- Where `arcsin (a + c * x)` is defined near `t`, so is `√(1 - (a + c * x) ^ 2)`, and it is
not zero there. -/
theorem InvCalc.arcsin_near (ic : InvCalc I) {a c : 𝕜} {r : 𝕜 → 𝕜}
    (h : ∀ᶠ x in 𝓝 t, I.fnDefined .arcsin (a + c * x)) (hac : a = 0 ∨ c ≠ 0)
    (hr : ∀ x, 1 - (a + c * x) ^ 2 = r x) :
    (∀ᶠ x in 𝓝 t, I.rootDefined (r x) 2) ∧ ∀ᶠ x in 𝓝 t, I.root (r x) 2 ≠ 0 := by
  have h1 : ∀ᶠ x in 𝓝 t, I.rootDefined (r x) 2 :=
    h.mono fun x h => hr x ▸ ic.arcsin_root _ h
  refine ⟨h1, (h1.and h.eventually_nhds).mono fun x ⟨hx, h⟩ => ic.root_ne hx ?_⟩
  rw [← hr x]
  by_cases hc : c = 0
  · simp [hc, hac.resolve_right (by simp [hc])]
  · exact ic.arcsin_ne (fun x => a + c * x) c x h
      (by simpa using ((hasDerivAt_id x).const_mul c).const_add a) hc

theorem InvCalc.arcsin_mul_near (ic : InvCalc I) {c : 𝕜} {r : 𝕜 → 𝕜}
    (h : ∀ᶠ x in 𝓝 t, I.fnDefined .arcsin (c * x)) (hr : ∀ x, 1 - (c * x) ^ 2 = r x) :
    (∀ᶠ x in 𝓝 t, I.rootDefined (r x) 2) ∧ ∀ᶠ x in 𝓝 t, I.root (r x) 2 ≠ 0 :=
  ic.arcsin_near (a := 0) (by simpa using h) (Or.inl rfl) (by simpa using hr)

theorem InvCalc.arcsinh_near (ic : InvCalc I) {u r : 𝕜 → 𝕜}
    (h : ∀ᶠ x in 𝓝 t, I.fnDefined .arcsinh (u x)) (hr : ∀ x, 1 + u x ^ 2 = r x) :
    (∀ᶠ x in 𝓝 t, I.rootDefined (r x) 2) ∧ ∀ᶠ x in 𝓝 t, I.root (r x) 2 ≠ 0 := by
  have h1 : ∀ᶠ x in 𝓝 t, I.rootDefined (r x) 2 ∧ r x ≠ 0 :=
    h.mono fun x h => hr x ▸ ic.arcsinh_root _ h
  exact ⟨h1.mono fun x h => h.1, h1.mono fun x h => ic.root_ne h.1 h.2⟩

/-- Where `arccosh (a + c * x)` is defined near `t`, so are `√(a + c * x - 1)` and
`√(a + c * x + 1)`, and neither is zero there. -/
theorem CoshCalc.near (hc : CoshCalc I) (ic : InvCalc I) {a c : 𝕜}
    (h : ∀ᶠ x in 𝓝 t, I.fnDefined .arccosh (a + c * x)) (hac : a = 0 ∨ c ≠ 0) :
    (∀ᶠ x in 𝓝 t, I.rootDefined (-1 + (a + c * x)) 2 ∧ I.rootDefined (1 + (a + c * x)) 2) ∧
      ∀ᶠ x in 𝓝 t, I.root (-1 + (a + c * x)) 2 ≠ 0 ∧ I.root (1 + (a + c * x)) 2 ≠ 0 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    have ha : a = 0 := hac.resolve_right (by simp)
    subst ha
    simpa [hc.zero] using h.self_of_nhds
  refine ⟨h.mono fun x h => ⟨(hc.root _ h).1, (hc.root _ h).2.1⟩, ?_⟩
  refine h.eventually_nhds.mono fun x h => ?_
  have hx := hc.root _ h.self_of_nhds
  exact ⟨ic.root_ne hx.1 (hc.ne (fun x => a + c * x) c x h
    (by simpa using ((hasDerivAt_id x).const_mul c).const_add a) hc0), ic.root_ne hx.2.1 hx.2.2⟩

theorem CoshCalc.mul_near (hc : CoshCalc I) (ic : InvCalc I) {c : 𝕜}
    (h : ∀ᶠ x in 𝓝 t, I.fnDefined .arccosh (c * x)) :
    (∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 ∧ I.rootDefined (1 + c * x) 2) ∧
      ∀ᶠ x in 𝓝 t, I.root (-1 + c * x) 2 ≠ 0 ∧ I.root (1 + c * x) 2 ≠ 0 := by
  simpa using hc.near ic (a := 0) (by simpa using h) (Or.inl rfl)

end

private theorem two_real : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
private theorem two_complex : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem InvCalc.real : InvCalc Interp.real where
  root_sq u h := Real.sq_sqrt h.2
  root u h hu := by
    have h0 : 0 < u := lt_of_le_of_ne h.2 (Ne.symm hu)
    have h1 := (Real.hasStrictDerivAt_sqrt h0.ne').hasDerivAt
    rw [one_div, mul_inv] at h1
    exact h1
  root_nhds u h hu := by
    have h0 : 0 < u := lt_of_le_of_ne h.2 (Ne.symm hu)
    filter_upwards [eventually_gt_nhds h0] with w hw using ⟨two_real, hw.le⟩
  arctanh_ne u h := by
    have h : -1 < u ∧ u < 1 := h
    nlinarith [h.1, h.2]
  arctanh u h := (RealDerivatives.artanh_strict h.1 h.2).hasDerivAt
  arctanh_nhds u h := Ioo_mem_nhds h.1 h.2
  arcsinh_root u _ := ⟨⟨two_real, by positivity⟩, by positivity⟩
  arcsinh u _ := (RealDerivatives.arsinh_strict u).hasDerivAt
  arcsinh_nhds _ _ := Eventually.of_forall fun _ => trivial
  arccos_iff _ := Iff.rfl
  arcsin_root u h := by
    have h : -1 ≤ u ∧ u ≤ 1 := h
    exact ⟨two_real, by nlinarith [h.1, h.2]⟩
  arcsin u h hu := by
    have h1 : u ≠ -1 := by rintro rfl; norm_num at hu
    have h2 : u ≠ 1 := by rintro rfl; norm_num at hu
    have h3 := Real.hasDerivAt_arcsin h1 h2
    rw [one_div] at h3
    exact h3
  arccos u h hu := by
    have h1 : u ≠ -1 := by rintro rfl; norm_num at hu
    have h2 : u ≠ 1 := by rintro rfl; norm_num at hu
    have h3 := Real.hasDerivAt_arccos h1 h2
    rw [one_div] at h3
    exact h3
  arcsin_nhds u h hu := by
    have h : -1 ≤ u ∧ u ≤ 1 := h
    have h1 : -1 < u := lt_of_le_of_ne h.1 (by rintro rfl; norm_num at hu)
    have h2 : u < 1 := lt_of_le_of_ne h.2 (by rintro rfl; norm_num at hu)
    filter_upwards [Ioo_mem_nhds h1 h2] with w hw using ⟨hw.1.le, hw.2.le⟩
  arcsin_ne f f' t h hf hf' h0 := by
    have h : ∀ᶠ w in 𝓝 t, -1 ≤ f w ∧ f w ≤ 1 := h
    have h1 : (f t - 1) * (f t + 1) = 0 := by linear_combination -h0
    rcases mul_eq_zero.1 h1 with h1 | h1
    · have h2 : IsLocalMax f t := h.mono fun w hw => by linarith [hw.2]
      exact hf' (h2.hasDerivAt_eq_zero hf)
    · have h2 : IsLocalMin f t := h.mono fun w hw => by linarith [hw.1]
      exact hf' (h2.hasDerivAt_eq_zero hf)

theorem ArctanCalc.real : ArctanCalc Interp.real where
  ne u _ := by positivity
  arctan u _ := by
    have h1 := Real.hasDerivAt_arctan u
    rw [one_div] at h1
    exact h1
  nhds _ _ := Eventually.of_forall fun _ => trivial

theorem CoshCalc.real : CoshCalc Interp.real where
  zero h := by
    have h : (1 : ℝ) ≤ 0 := h
    norm_num at h
  root u h := by
    have h : 1 ≤ u := h
    exact ⟨⟨two_real, by linarith⟩, ⟨two_real, by linarith⟩, by positivity⟩
  arccosh u h hu := by
    have h : 1 ≤ u := h
    have h1 : 1 < u := lt_of_le_of_ne h (by rintro rfl; norm_num at hu)
    have h2 := (RealDerivatives.arcosh_strict h1).hasDerivAt
    have h3 : Real.sqrt (u ^ 2 - 1) = Real.sqrt (-1 + u) * Real.sqrt (1 + u) := by
      rw [← Real.sqrt_mul (by linarith)]
      congr 1
      ring
    rw [h3, mul_inv] at h2
    exact h2
  nhds u h hu := by
    have h : 1 ≤ u := h
    have h1 : 1 < u := lt_of_le_of_ne h (by rintro rfl; norm_num at hu)
    exact (eventually_gt_nhds h1).mono fun _ h => h.le
  ne f f' t h hf hf' h0 := by
    have h : ∀ᶠ w in 𝓝 t, 1 ≤ f w := h
    have h2 : IsLocalMin f t := h.mono fun w hw => by linarith
    exact hf' (h2.hasDerivAt_eq_zero hf)

theorem InvCalc.complex : InvCalc Interp.complex where
  root_sq u _ := SymDeriv.FnC.sqrt_sq u
  root u h hu := by
    have h0 : u ∈ Complex.slitPlane := h.2.resolve_right hu
    have h1 := (SymDeriv.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) h0).hasDerivAt
    rw [one_div, mul_inv] at h1
    exact h1
  root_nhds u h hu := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds (h.2.resolve_right hu)] with w hw using
      ⟨two_complex, Or.inl hw⟩
  arctanh_ne u h h0 := by
    have h1 : (1 + u) * (1 - u) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact Complex.slitPlane_ne_zero h.1 h1
    · exact Complex.slitPlane_ne_zero h.2 h1
  arctanh u h := by
    have h1 := Complex.slitPlane_ne_zero h.1
    have h2 := Complex.slitPlane_ne_zero h.2
    have d1 := ((hasDerivAt_id' u).const_add 1).clog h.1
    have d2 := ((hasDerivAt_id' u).const_sub 1).clog h.2
    refine ((d1.sub d2).div_const 2).congr_deriv ?_
    have h3 : 1 - u ^ 2 ≠ 0 := by
      rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring]
      exact mul_ne_zero h1 h2
    field_simp
    ring
  arctanh_nhds u h :=
    ((continuous_const.add continuous_id).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds h.1)).and
      ((continuous_const.sub continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds h.2))
  arcsinh_root u h := by
    have h : 1 + u ^ 2 ∈ Complex.slitPlane := by rw [add_comm]; exact h
    exact ⟨⟨two_complex, Or.inl h⟩, Complex.slitPlane_ne_zero h⟩
  arcsinh u h := by
    have h1 := (SymDeriv.FnC.hasStrictDerivAt_arcsinh h).hasDerivAt
    rw [one_div, add_comm (u ^ 2) 1] at h1
    exact h1
  arcsinh_nhds u h :=
    ((continuous_pow 2).add continuous_const).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds h)
  arccos_iff _ := Iff.rfl
  arcsin_root u h := ⟨two_complex, Or.inl h⟩
  arcsin u h _ := by
    have h1 := (SymDeriv.FnC.hasStrictDerivAt_arcsin h).hasDerivAt
    rw [one_div] at h1
    exact h1
  arccos u h _ := by
    have h1 := (SymDeriv.FnC.hasStrictDerivAt_arcsin h).hasDerivAt.const_sub ((Real.pi : ℂ) / 2)
    rw [one_div] at h1
    exact h1
  arcsin_nhds u h _ :=
    (continuous_const.sub (continuous_pow 2)).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds h)
  arcsin_ne f f' t h _ _ := Complex.slitPlane_ne_zero h.self_of_nhds

theorem InvValues.real : InvValues Interp.real where
  sin_arcsin _ h := Real.sin_arcsin h.1 h.2
  cos_arcsin u _ := Real.cos_arcsin u
  cos_arccos _ h := Real.cos_arccos h.1 h.2
  sin_arccos u _ := Real.sin_arccos u
  sinh_arcsinh u _ := Real.sinh_arsinh u
  cosh_arcsinh u _ := Real.cosh_arsinh u
  arctanh_ln u h := by
    have h : -1 < u ∧ u < 1 := h
    have h1 : 0 < 1 + u := by linarith [h.1]
    have h2 : 0 < 1 + -u := by linarith [h.2]
    refine ⟨h1, h2, ?_⟩
    have h3 : Real.artanh u = 1 / 2 * Real.log ((1 + u) / (1 - u)) :=
      Real.artanh_eq_half_log ⟨h.1.le, h.2.le⟩
    rw [Real.log_div h1.ne' (by linarith [h.2]), sub_eq_add_neg 1 u] at h3
    refine h3.trans ?_
    show _ = 2⁻¹ * Real.log (1 + u) + -(2⁻¹ * Real.log (1 + -u))
    ring

theorem CoshValues.real : CoshValues Interp.real where
  cosh_arccosh _ h := Real.cosh_arcosh h
  sinh_arccosh u h := by
    have h : 1 ≤ u := h
    have h1 : Real.sinh (Real.arcosh u) = Real.sqrt (u ^ 2 - 1) := Real.sinh_arcosh h
    have h2 : Real.sqrt (u ^ 2 - 1) = Real.sqrt (-1 + u) * Real.sqrt (1 + u) := by
      rw [← Real.sqrt_mul (by linarith)]
      congr 1
      ring
    exact h1.trans h2

private theorem exp_arcsin (u : ℂ) :
    Complex.exp (FnC.arcsin u * Complex.I) = Complex.I * u + FnC.sqrt (1 - u ^ 2) ∧
      Complex.exp (-FnC.arcsin u * Complex.I) = -Complex.I * u + FnC.sqrt (1 - u ^ 2) := by
  have hs := SymDeriv.FnC.sqrt_sq (1 - u ^ 2)
  have hm : (Complex.I * u + FnC.sqrt (1 - u ^ 2)) * (-Complex.I * u + FnC.sqrt (1 - u ^ 2)) =
      1 := by
    linear_combination hs - u ^ 2 * Complex.I_sq
  have h0 : Complex.I * u + FnC.sqrt (1 - u ^ 2) ≠ 0 := left_ne_zero_of_mul_eq_one hm
  have h1 : Complex.exp (FnC.arcsin u * Complex.I) = Complex.I * u + FnC.sqrt (1 - u ^ 2) := by
    rw [FnC.arcsin, show -Complex.I * Complex.log (Complex.I * u + FnC.sqrt (1 - u ^ 2)) *
      Complex.I = Complex.log (Complex.I * u + FnC.sqrt (1 - u ^ 2)) by
        linear_combination -Complex.log (Complex.I * u + FnC.sqrt (1 - u ^ 2)) * Complex.I_sq]
    exact Complex.exp_log h0
  refine ⟨h1, ?_⟩
  rw [neg_mul, Complex.exp_neg, h1]
  exact (eq_inv_of_mul_eq_one_right hm).symm

private theorem cx_sin_arcsin (u : ℂ) : Complex.sin (FnC.arcsin u) = u := by
  rw [Complex.sin, (exp_arcsin u).1, (exp_arcsin u).2]
  linear_combination -u * Complex.I_sq

private theorem cx_cos_arcsin (u : ℂ) :
    Complex.cos (FnC.arcsin u) = FnC.sqrt (1 - u ^ 2) := by
  rw [Complex.cos, (exp_arcsin u).1, (exp_arcsin u).2]
  ring

private theorem exp_arcsinh (u : ℂ) :
    Complex.exp (FnC.arcsinh u) = u + FnC.sqrt (1 + u ^ 2) ∧
      Complex.exp (-FnC.arcsinh u) = -u + FnC.sqrt (1 + u ^ 2) := by
  have hs := SymDeriv.FnC.sqrt_sq (1 + u ^ 2)
  have hm : (u + FnC.sqrt (1 + u ^ 2)) * (-u + FnC.sqrt (1 + u ^ 2)) = 1 := by
    linear_combination hs
  have h1 : Complex.exp (FnC.arcsinh u) = u + FnC.sqrt (1 + u ^ 2) := by
    rw [FnC.arcsinh, add_comm (u ^ 2) 1]
    exact Complex.exp_log (left_ne_zero_of_mul_eq_one hm)
  refine ⟨h1, ?_⟩
  rw [Complex.exp_neg, h1]
  exact (eq_inv_of_mul_eq_one_right hm).symm

theorem InvValues.complex : InvValues Interp.complex where
  arctanh_ln u h := by
    have h2 : 1 + -u ∈ Complex.slitPlane := by rw [← sub_eq_add_neg]; exact h.2
    refine ⟨Complex.slitPlane_ne_zero h.1, Complex.slitPlane_ne_zero h2, ?_⟩
    show (Complex.log (1 + u) - Complex.log (1 - u)) / 2 =
      2⁻¹ * Complex.log (1 + u) + -(2⁻¹ * Complex.log (1 + -u))
    rw [sub_eq_add_neg 1 u]
    ring
  sin_arcsin u _ := cx_sin_arcsin u
  cos_arcsin u _ := cx_cos_arcsin u
  cos_arccos u _ := (Complex.cos_pi_div_two_sub _).trans (cx_sin_arcsin u)
  sin_arccos u _ := (Complex.sin_pi_div_two_sub _).trans (cx_cos_arcsin u)
  sinh_arcsinh u _ := by
    show Complex.sinh (FnC.arcsinh u) = u
    rw [Complex.sinh, (exp_arcsinh u).1, (exp_arcsinh u).2]
    ring
  cosh_arcsinh u _ := by
    show Complex.cosh (FnC.arcsinh u) = FnC.sqrt (1 + u ^ 2)
    rw [Complex.cosh, (exp_arcsinh u).1, (exp_arcsinh u).2]
    ring

end OSR.FractionalPower
