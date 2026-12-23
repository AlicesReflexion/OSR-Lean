module

public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootLeaves

@[expose] public section

/-!
# Rules for the trigonometric functions

What the proofs from `Laws.reduction` need for sines and cosines, and for rules whose result has no
integral.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem FunCalc.cos_sq_eq (F : FunCalc I) (u : 𝕜) : I.cos u ^ 2 = 1 - I.sin u ^ 2 := by
  linear_combination F.sq u

theorem FunCalc.sec_ne_zero (F : FunCalc I) {u : 𝕜} (h : I.fnDefined .sec u) : I.fn .sec u ≠ 0 := by
  rw [F.sec_eq]; exact inv_ne_zero (F.sec_ne u h)

theorem FunCalc.csc_ne_zero (F : FunCalc I) {u : 𝕜} (h : I.fnDefined .csc u) : I.fn .csc u ≠ 0 := by
  rw [F.csc_eq]; exact inv_ne_zero (F.csc_ne u h)

theorem FunCalc.tan_sec (F : FunCalc I) (u : 𝕜) : I.tan u = I.sin u * I.fn .sec u := by
  rw [F.tan_eq, F.sec_eq]

theorem FunCalc.cot_csc (F : FunCalc I) (u : 𝕜) : I.fn .cot u = I.cos u * I.fn .csc u := by
  rw [F.cot_eq, F.csc_eq]

theorem FunCalc.cos_sec (F : FunCalc I) (u : 𝕜) : I.cos u = (I.fn .sec u)⁻¹ := by
  rw [F.sec_eq, inv_inv]

theorem FunCalc.sin_csc (F : FunCalc I) (u : 𝕜) : I.sin u = (I.fn .csc u)⁻¹ := by
  rw [F.csc_eq, inv_inv]

theorem FunCalc.sin_sq_sec (F : FunCalc I) (u : 𝕜) : I.sin u ^ 2 = 1 - (I.fn .sec u)⁻¹ ^ 2 := by
  rw [F.sec_eq, inv_inv]; linear_combination F.sq u

theorem FunCalc.cos_sq_csc (F : FunCalc I) (u : 𝕜) : I.cos u ^ 2 = 1 - (I.fn .csc u)⁻¹ ^ 2 := by
  rw [F.csc_eq, inv_inv]; linear_combination F.sq u

theorem FunCalc.tan_sq_cos (F : FunCalc I) {u : 𝕜} (h : I.cos u ≠ 0) :
    I.tan u ^ 2 = (I.cos u)⁻¹ ^ 2 - 1 := by
  rw [F.tan_eq]; field_simp; linear_combination F.sq u

theorem FunCalc.cot_sq_sin (F : FunCalc I) {u : 𝕜} (h : I.sin u ≠ 0) :
    I.fn .cot u ^ 2 = (I.sin u)⁻¹ ^ 2 - 1 := by
  rw [F.cot_eq]; field_simp; linear_combination F.sq u

theorem FunCalc.tan_sq_sec (F : FunCalc I) {u : 𝕜} (h : I.cos u ≠ 0) :
    I.tan u ^ 2 = I.fn .sec u ^ 2 - 1 := by
  rw [F.tan_sq_cos h, F.sec_eq]

theorem FunCalc.cot_sq_csc (F : FunCalc I) {u : 𝕜} (h : I.sin u ≠ 0) :
    I.fn .cot u ^ 2 = I.fn .csc u ^ 2 - 1 := by
  rw [F.cot_sq_sin h, F.csc_eq]

theorem FunCalc.cot_tan (F : FunCalc I) (u : 𝕜) : I.fn .cot u = (I.tan u)⁻¹ := by
  rw [F.tan_eq, F.cot_eq, mul_inv, inv_inv, mul_comm]

theorem FunCalc.sin_ne_zero_of_tan (F : FunCalc I) {u : 𝕜} (h : I.tan u ≠ 0) : I.sin u ≠ 0 :=
  left_ne_zero_of_mul (F.tan_eq u ▸ h)

theorem FunCalc.cos_ne_zero_of_cot (F : FunCalc I) {u : 𝕜} (h : I.fn .cot u ≠ 0) : I.cos u ≠ 0 :=
  left_ne_zero_of_mul (F.cot_eq u ▸ h)

/-- `b + a sin u` is not zero where `a + b csc u` is not. -/
theorem FunCalc.sine_sum_of_csc (F : FunCalc I) {a b u : 𝕜} (hs : I.sin u ≠ 0)
    (h : a + b * I.fn .csc u ≠ 0) : b + a * I.sin u ≠ 0 := fun h0 => h (by
  rw [F.csc_eq]
  linear_combination (I.sin u)⁻¹ * h0 - a * mul_inv_cancel₀ hs)

/-- `b + a cos u` is not zero where `a + b sec u` is not. -/
theorem FunCalc.cosine_sum_of_sec (F : FunCalc I) {a b u : 𝕜} (hs : I.cos u ≠ 0)
    (h : a + b * I.fn .sec u ≠ 0) : b + a * I.cos u ≠ 0 := fun h0 => h (by
  rw [F.sec_eq]
  linear_combination (I.cos u)⁻¹ * h0 - a * mul_inv_cancel₀ hs)

/-- Where the square root of `g` is defined near `t`, `g` has no simple zero at `t`: near such a
zero it takes every small value. -/
theorem _root_.OSR.Toolkit.RootEdge.ne_zero [CompleteSpace 𝕜] (E : Toolkit.RootEdge I) {g : 𝕜 → 𝕜} {g' t : 𝕜}
    (hg : HasStrictDerivAt g g' t) (h' : g t = 0 → g' ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (g v) 2) : g t ≠ 0 := fun h0 => by
  have h1 : ∀ᶠ w in 𝓝 (g t), I.rootDefined w 2 := by
    rw [← hg.map_nhds_eq (h' h0)]
    exact h
  rw [h0] at h1
  exact E.quadratic 0 1 0 0 (h1.mono fun v hv => by simpa using hv) (by simp) (by simp)

/-- The square root of `a + b sin (e + f x)` with `a² ≠ b²` is not defined around a zero. -/
structure SineEdge (I : Interp 𝕜) : Prop where
  ne_zero : ∀ a b e f t : 𝕜, f ≠ 0 → a ^ 2 - b ^ 2 ≠ 0 →
    (∀ᶠ v in 𝓝 t, I.rootDefined (a + b * I.sin (e + f * v)) 2) → a + b * I.sin (e + f * t) ≠ 0

theorem SineEdge.of [CompleteSpace 𝕜] (E : Toolkit.RootEdge I) (F : FunCalc I)
    (S : ∀ u, HasStrictDerivAt I.sin (I.cos u) u) : SineEdge I where
  ne_zero a b e f t hf hab h := by
    have hp : HasStrictDerivAt (fun v => e + f * v) f t := by
      simpa using ((hasStrictDerivAt_id t).const_mul f).const_add e
    have hg : HasStrictDerivAt (fun v => a + b * I.sin (e + f * v)) (b * (I.cos (e + f * t) * f)) t :=
      (((S _).comp t hp).const_mul b).const_add a
    refine E.ne_zero (g := fun v => a + b * I.sin (e + f * v)) hg (fun h0 => ?_) h
    have h1 : a + b * I.sin (e + f * t) = 0 := h0
    refine mul_ne_zero (fun hb => hab ?_) (mul_ne_zero (fun hc => hab ?_) hf)
    · rw [hb] at h1 ⊢
      linear_combination a * h1
    · have := F.sq (e + f * t)
      rw [hc] at this
      linear_combination (a - b * I.sin (e + f * t)) * h1 + b ^ 2 * this

theorem strict_sin_real (u : ℝ) : HasStrictDerivAt Interp.real.sin (Interp.real.cos u) u :=
  Real.hasStrictDerivAt_sin u

theorem strict_sin_complex (u : ℂ) :
    HasStrictDerivAt Interp.complex.sin (Interp.complex.cos u) u :=
  Complex.hasStrictDerivAt_sin u

theorem SineEdge.real : SineEdge Interp.real := .of .real .real strict_sin_real

theorem SineEdge.complex : SineEdge Interp.complex :=
  .of .complex .complex strict_sin_complex

theorem SineEdge.realWith (E : Ext ℝ) : SineEdge (Interp.real.withExt E) := ⟨SineEdge.real.ne_zero⟩

theorem SineEdge.complexWith (E : Ext ℂ) : SineEdge (Interp.complex.withExt E) :=
  ⟨SineEdge.complex.ne_zero⟩

/-- A result without an integral. -/
theorem AntiderivRecHoldsF.noIntegrals {x : String} {cs : List Cond} {F G : Expr}
    (h : AntiderivRecHoldsF I P x cs F G []) : AntiderivHoldsUnderF I P x cs F G := by
  intro env hc t hF
  have := (h env hc t hF).2 (fun _ _ => 0) (by simp)
  simpa [recEnv] using this

section Excluded

open OSR.Toolkit

variable {cs : List Cond} {F G : Expr} {ints : List (String × Expr)} {a b c d : String}

/-- The integrand away from the zeros of `e`, written with an inverse for `Laws.reduction`. -/
theorem AntiderivRecHoldsF.away_one [CharZero 𝕜] {x : String} (e : Expr)
    (h : AntiderivRecHoldsF I P x cs
      (.app2 .add (.app2 .mul (.int 0) (.pow e (.int (-1)))) F) G ints) :
    AntiderivRecHoldsF I P x cs (away F [e]) G ints := by
  intro env hc t hF
  have he : ∀ A, evalF I P A (away F [e]) =
      evalF I P A (.app2 .add (.app2 .mul (.int 0) (.pow e (.int (-1)))) F) := fun A => by
    rw [evalF_away, eval_add, eval_mul, eval_int, Int.cast_zero, zero_mul, zero_add]
  rw [he]
  refine h env hc t (hF.mono fun v hv => ?_)
  obtain ⟨h1, h2⟩ := (definedF_away _ _ _ _ _).1 hv
  have h3 := h2 e (List.mem_singleton_self _)
  exact ⟨⟨trivial, defined_inv e h3.1 h3.2⟩, h1⟩

/-- `a + b x` -/
abbrev phase (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

theorem hasDerivAt_phase (e f t : 𝕜) : HasDerivAt (fun v => e + f * v) f t := by
  simpa using ((hasDerivAt_id' t).const_mul f).const_add e

theorem FunCalc.cos_isolated (C : FunCalc I) (e : 𝕜) {f : 𝕜} (hf : f ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, I.cos (e + f * v) ≠ 0 :=
  eventually_ne_zero_of_hasDerivAt ((C.cos _).comp t (hasDerivAt_phase e f t)) fun h =>
    mul_ne_zero (neg_ne_zero.2 fun hs => by
      have := C.sq (e + f * t)
      simp [show I.cos (e + f * t) = 0 from h, hs] at this) hf

theorem FunCalc.sin_isolated (C : FunCalc I) (e : 𝕜) {f : 𝕜} (hf : f ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, I.sin (e + f * v) ≠ 0 :=
  eventually_ne_zero_of_hasDerivAt ((C.sin _).comp t (hasDerivAt_phase e f t)) fun h =>
    mul_ne_zero (fun hs => by
      have := C.sq (e + f * t)
      simp [show I.sin (e + f * t) = 0 from h, hs] at this) hf

/-- The zeros of `a + b sin (e + f x)` are isolated, the double ones for `a² = b²` too. -/
theorem FunCalc.sine_sum_isolated (C : FunCalc I) (a e : 𝕜) {b f : 𝕜} (hb : b ≠ 0) (hf : f ≠ 0)
    (t : 𝕜) : ∀ᶠ v in 𝓝[≠] t, a + b * I.sin (e + f * v) ≠ 0 := by
  by_cases hab : a ^ 2 = b ^ 2
  · refine (C.cos_isolated e hf t).mono fun v hv h => hv ?_
    have := C.sq (e + f * v)
    refine pow_eq_zero_iff two_ne_zero |>.1 (mul_left_cancel₀ (pow_ne_zero 2 hb) ?_)
    linear_combination b ^ 2 * this - (b * I.sin (e + f * v) - a) * h - hab
  · refine eventually_ne_zero_of_hasDerivAt
      ((((C.sin _).comp t (hasDerivAt_phase e f t)).const_mul b).const_add a) fun h =>
        mul_ne_zero hb (mul_ne_zero (fun hc => hab ?_) hf)
    have := C.sq (e + f * t)
    have h' : a + b * I.sin (e + f * t) = 0 := h
    rw [hc] at this
    linear_combination (a - b * I.sin (e + f * t)) * h' + b ^ 2 * this

theorem excludedIsolatedF_sin (C : FunCalc I) (ha : a ≠ "x") (hb : b ≠ "x")
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0) :
    ExcludedIsolatedF I P "x" cs F [.app1 .sin (phase a b)] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  refine (C.sin_isolated (env a) (h env hc) t).mono fun v hv => ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  simpa only [evalF, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]

theorem excludedIsolatedF_cos (C : FunCalc I) (ha : a ≠ "x") (hb : b ≠ "x")
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env b ≠ 0) :
    ExcludedIsolatedF I P "x" cs F [.app1 .cos (phase a b)] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  refine (C.cos_isolated (env a) (h env hc) t).mono fun v hv => ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  simpa only [evalF, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]

theorem excludedIsolatedF_sine_sum (C : FunCalc I) (hc : c ≠ "x") (hd : d ≠ "x") (ha : a ≠ "x")
    (hb : b ≠ "x")
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → env d ≠ 0 ∧ env b ≠ 0) :
    ExcludedIsolatedF I P "x" cs F
      [.app2 .add (.var c) (.app2 .mul (.var d) (.app1 .sin (phase a b)))] := by
  intro env hcs t _ e he
  obtain rfl := List.mem_singleton.1 he
  refine (C.sine_sum_isolated (env c) (env a) (h env hcs).1 (h env hcs).2 t).mono fun v hv =>
    ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ?_⟩
  simpa only [evalF, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb,
    Function.update_of_ne hc, Function.update_of_ne hd]

end Excluded

end OSR.FractionalPower
