module

public import OSR.HeadSemantics
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-!
# Rules that leave out branch cuts

A rule with `CRule.offCut` is stated for the integrand `cutAway F es` (`OSR.HeadSemantics`).

* `definedF_cutAway_real` and `definedF_cutAway_complex` read its domain off: `F` is defined, and
  every `e ∈ es` is positive, or in the slit plane `ℂ \ (-∞, 0]`.
* `cutThin_complex` shows over ℂ that the points left out contain no open region.  It is enough
  that near each point every `e ∈ es` is continuous, and has a nonzero derivative at points as
  close as one likes.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section Domain

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {env : String → 𝕜}

theorem evalF_cutAway (F : Expr) (es : List Expr) :
    evalF I P env (cutAway F es) = evalF I P env F := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [cutAway, evalF, ih]

theorem one_half_ne_int (k : ℤ) : (1 : 𝕜) / 2 ≠ k := fun h => by
  have h1 : ((1 : ℤ) : 𝕜) = ((k * 2 : ℤ) : 𝕜) := by
    push_cast; exact (div_eq_iff two_ne_zero).1 h
  have := Int.cast_injective h1
  omega

theorem definedF_cutAway {Off : 𝕜 → Prop} (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) (F : Expr)
    (es : List Expr) : DefinedF I P env (cutAway F es) ↔
      DefinedF I P env F ∧ ∀ e ∈ es, DefinedF I P env e ∧ Off (evalF I P env e) := by
  have h2 : ¬∃ n, I.toInt? ((1 : 𝕜) / 2) = some n := fun ⟨n, h⟩ =>
    one_half_ne_int n ((I.toInt?_eq _ _).1 h)
  induction es with
  | nil => simp [cutAway]
  | cons e es ih =>
    have h3 : ¬∃ n, I.toInt? ((1 : 𝕜) / 2) = some n ∧ (n < 0 → evalF I P env e ≠ 0) :=
      fun ⟨n, h, _⟩ => h2 ⟨n, h⟩
    simp only [cutAway, DefinedF, evalF, Int.cast_one, Int.cast_ofNat, ih, h3, hP, and_false,
      false_or, true_and, List.forall_mem_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    tauto

end Domain

theorem definedF_cutAway_real {E : Ext ℝ} {env : String → ℝ} (F : Expr) (es : List Expr) :
    DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env (cutAway F es) ↔
      DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env F ∧
        ∀ e ∈ es, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env e ∧
          0 < evalF (Interp.real.withExt E) (PowerExt.realWith E) env e :=
  definedF_cutAway (Off := (0 < ·)) (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int) F es

theorem definedF_cutAway_complex {E : Ext ℂ} {env : String → ℂ} (F : Expr) (es : List Expr) :
    DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env (cutAway F es) ↔
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env F ∧
        ∀ e ∈ es, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env e ∧
          evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env e ∈ Complex.slitPlane :=
  definedF_cutAway (Off := (· ∈ Complex.slitPlane))
    (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int) F es

/-- A function with a nonzero derivative at `s` is off the cut at points as close to `s` as one
likes. -/
theorem frequently_slitPlane {f : ℂ → ℂ} {f' s : ℂ} (h : HasDerivAt f f' s) (h0 : f' ≠ 0) :
    ∃ᶠ v in 𝓝 s, f v ∈ Complex.slitPlane := by
  intro hn
  have hn : ∀ᶠ v in 𝓝 s, (f v).im = 0 := hn.mono fun v hv => by
    by_contra hi
    exact hv (.inr hi)
  have hc : HasDerivAt (fun r : ℝ => s + r * (Complex.I / f')) (Complex.I / f') 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (Complex.I / f')).const_add s
  have h1 : HasDerivAt (fun r : ℝ => f (s + r * (Complex.I / f'))) Complex.I 0 := by
    have := (show HasDerivAt f f' (s + ((0 : ℝ) : ℂ) * (Complex.I / f')) by simpa using h).comp 0 hc
    exact this.congr_deriv (mul_div_cancel₀ _ h0)
  have h2 : HasDerivAt (fun r : ℝ => (f (s + r * (Complex.I / f'))).im) 1 0 := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    rwa [show Complex.imCLM Complex.I = 1 from Complex.I_im] at this
  have ht : Tendsto (fun r : ℝ => s + r * (Complex.I / f')) (𝓝 0) (𝓝 s) := by
    simpa using hc.continuousAt.tendsto
  exact one_ne_zero (h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (ht.eventually hn)))

/-- `CutThin` over ℂ. -/
theorem cutThin_complex {E : Ext ℂ} {x : String} {cs : List Cond} {F : Expr} {es : List Expr}
    (h : ∀ env : String → ℂ,
      (∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env x v) F) → ∀ e ∈ es, ∃ᶠ s in 𝓝 t,
          (∀ᶠ v in 𝓝 s, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
            (Function.update env x v) e) ∧
          (∀ᶠ v in 𝓝 s, ContinuousAt (fun v => evalF (Interp.complex.withExt E)
            (PowerExt.complexWith E) (Function.update env x v) e) v) ∧
          ∃ f' ≠ 0, HasDerivAt (fun v => evalF (Interp.complex.withExt E)
            (PowerExt.complexWith E) (Function.update env x v) e) f' s) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F es := by
  intro env hc
  induction es with
  | nil => exact fun t ht => (eventually_eventually_nhds.2 ht).frequently
  | cons e es ih =>
    intro t ht
    have h1 := ih fun env hc t ht e he => h env hc t ht e (List.mem_cons_of_mem _ he)
    refine frequently_nhds_iff.2 fun U hU hUo => ?_
    obtain ⟨s, hsU, hs⟩ := frequently_nhds_iff.1 (h1 t ht) U hU hUo
    have hF := hs.mono fun v hv => ((definedF_cutAway_complex F es).1 hv).1
    have hN : ∀ᶠ v in 𝓝 s, v ∈ U ∧ ∀ᶠ w in 𝓝 v, DefinedF (Interp.complex.withExt E)
        (PowerExt.complexWith E) (Function.update env x w) (cutAway F es) :=
      Filter.Eventually.and (hUo.mem_nhds hsU) (eventually_eventually_nhds.2 hs)
    obtain ⟨p, ⟨hd, hcont, f', h0, hf⟩, hpU, hp⟩ :=
      ((h env hc s hF e List.mem_cons_self).and_eventually hN).exists
    obtain ⟨q, hq, hqU, hqd, hqc, hqp⟩ := ((frequently_slitPlane hf h0).and_eventually
      (Filter.Eventually.and (hUo.mem_nhds hpU) ((eventually_eventually_nhds.2 hd).and
        (hcont.and (eventually_eventually_nhds.2 hp))))).exists
    refine ⟨q, hqU, ?_⟩
    filter_upwards [hqd, hqc.eventually (Complex.isOpen_slitPlane.mem_nhds hq), hqp] with v h2 h3 h4
    have h4 := (definedF_cutAway_complex F es).1 h4
    exact (definedF_cutAway_complex F (e :: es)).2
      ⟨h4.1, List.forall_mem_cons.2 ⟨⟨h2, h3⟩, h4.2⟩⟩

/-- `f` has a nonzero derivative at every point near `t` other than `t` itself. -/
def Varies (t : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ f' : ℂ → ℂ, ∀ᶠ v in 𝓝[≠] t, HasDerivAt f (f' v) v ∧ f' v ≠ 0

namespace Varies

variable {t : ℂ} {f : ℂ → ℂ}

theorem var (t : ℂ) : Varies t fun v => v :=
  ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

theorem const_mul (h : Varies t f) {c : ℂ} (hc : c ≠ 0) : Varies t fun v => c * f v :=
  let ⟨f', h⟩ := h
  ⟨fun v => c * f' v, h.mono fun _ h => ⟨h.1.const_mul c, mul_ne_zero hc h.2⟩⟩

theorem const_add (h : Varies t f) (c : ℂ) : Varies t fun v => c + f v :=
  let ⟨f', h⟩ := h
  ⟨f', h.mono fun _ h => ⟨h.1.const_add c, h.2⟩⟩

/-- A power with a constant exponent, where it is defined. -/
theorem pow (h : Varies t f) {p : ℂ} (hp : p ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, f v ∈ Complex.slitPlane ∨ (f v ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    Varies t fun v => f v ^ p := by
  obtain ⟨f', h⟩ := h
  refine ⟨fun v => p * f v ^ (p - 1) * f' v, ?_⟩
  filter_upwards [h, nhdsWithin_le_nhds hd] with v hv hdv
  have h0 : f v ≠ 0 := hdv.elim Complex.slitPlane_ne_zero (·.1)
  exact ⟨((PowerCalc.complex.deriv _ _ hdv).comp v hv.1),
    mul_ne_zero (mul_ne_zero hp (by simp [Complex.cpow_eq_zero_iff, h0])) hv.2⟩

/-- An outer function `g` with a nonzero derivative at the values of `f`. -/
theorem comp (h : Varies t f) {g g' : ℂ → ℂ}
    (hg : ∀ᶠ v in 𝓝 t, HasDerivAt g (g' (f v)) (f v) ∧ g' (f v) ≠ 0) :
    Varies t fun v => g (f v) := by
  obtain ⟨f', h⟩ := h
  refine ⟨fun v => g' (f v) * f' v, ?_⟩
  filter_upwards [h, nhdsWithin_le_nhds hg] with v hv hgv
  exact ⟨hgv.1.comp v hv.1, mul_ne_zero hgv.2 hv.2⟩

/-- `(a + b v)/(c + d v)`. -/
theorem moebius {a b c d : ℂ} (h : b * c + -(a * d) ≠ 0) (hd : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0) :
    Varies t fun v => (a + b * v) * (c + d * v)⁻¹ := by
  refine ⟨fun v => (b * c + -(a * d)) * (c + d * v)⁻¹ ^ 2, nhdsWithin_le_nhds (hd.mono fun v hv =>
    ⟨?_, mul_ne_zero h (pow_ne_zero _ (inv_ne_zero hv))⟩)⟩
  have h1 := ((hasDerivAt_id' v).const_mul b).const_add a
  have h2 := (((hasDerivAt_id' v).const_mul d).const_add c).fun_inv hv
  refine (h1.fun_mul h2).congr_deriv ?_
  field_simp
  ring

/-- `v²`; its derivative is 0 at the point `t = 0` only. -/
theorem sq (t : ℂ) : Varies t fun v => v ^ 2 := by
  have h0 : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
    rcases eq_or_ne t 0 with rfl | h
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
  exact ⟨fun v => 2 * v, h0.mono fun v hv => ⟨by simpa using (hasDerivAt_id' v).fun_pow 2,
    mul_ne_zero two_ne_zero hv⟩⟩

/-- `(a + b v)^p (c + d v)^q` with `p + q = 0`. -/
theorem moebius_pow {a b c d p q : ℂ} (h : b * c + -(a * d) ≠ 0) (hpq : p + q = 0) (hp : p ≠ 0)
    (h1 : ∀ᶠ v in 𝓝 t, a + b * v ∈ Complex.slitPlane ∨ (a + b * v ≠ 0 ∧ ∃ k : ℤ, p = k))
    (h2 : ∀ᶠ v in 𝓝 t, c + d * v ∈ Complex.slitPlane ∨ (c + d * v ≠ 0 ∧ ∃ k : ℤ, q = k)) :
    Varies t fun v => (a + b * v) ^ p * (c + d * v) ^ q := by
  refine ⟨fun v => (a + b * v) ^ p * (c + d * v) ^ q * (p * (b * c + -(a * d)) *
    ((a + b * v) * (c + d * v))⁻¹), nhdsWithin_le_nhds ?_⟩
  filter_upwards [h1, h2] with v hv hw
  have hA : a + b * v ≠ 0 := hv.elim Complex.slitPlane_ne_zero (·.1)
  have hC : c + d * v ≠ 0 := hw.elim Complex.slitPlane_ne_zero (·.1)
  have k1 := (PowerCalc.complex.deriv _ _ hv).comp v (((hasDerivAt_id' v).const_mul b).const_add a)
  have k2 := (PowerCalc.complex.deriv _ _ hw).comp v (((hasDerivAt_id' v).const_mul d).const_add c)
  refine ⟨(k1.fun_mul k2).congr_deriv ?_, mul_ne_zero
    (mul_ne_zero (by simp [Complex.cpow_eq_zero_iff, hA]) (by simp [Complex.cpow_eq_zero_iff, hC]))
    (mul_ne_zero (mul_ne_zero hp h) (inv_ne_zero (mul_ne_zero hA hC)))⟩
  change p * (a + b * v) ^ (p - 1) * (b * 1) * (c + d * v) ^ q +
    (a + b * v) ^ p * (q * (c + d * v) ^ (q - 1) * (d * 1)) = _
  rw [Complex.cpow_sub _ _ hA, Complex.cpow_sub _ _ hC, Complex.cpow_one, Complex.cpow_one]
  obtain rfl : q = -p := by linear_combination hpq
  rw [show b * c + -(a * d) = b * (c + d * v) - d * (a + b * v) by ring]
  generalize (a + b * v) ^ p = X, (c + d * v) ^ (-p) = Y
  generalize a + b * v = A, c + d * v = C at hA hC ⊢
  field_simp
  ring

/-- `F ^ f v`, where it is defined. -/
theorem const_pow (h : Varies t f) {F : ℂ} (hF : F ≠ 1)
    (hd : ∀ᶠ v in 𝓝 t, F ∈ Complex.slitPlane ∨ (F ≠ 0 ∧ ∃ k : ℤ, f v = k)) :
    Varies t fun v => F ^ f v := by
  by_cases hs : F ∈ Complex.slitPlane
  · have h0 := Complex.slitPlane_ne_zero hs
    refine h.comp (g := fun w => F ^ w) (g' := fun w => F ^ w * Complex.log F) (.of_forall fun v =>
      ⟨(Complex.hasStrictDerivAt_const_cpow (.inl h0)).hasDerivAt, mul_ne_zero
        (by simp [Complex.cpow_eq_zero_iff, h0]) ((ExpBase.complex Ext.none).ln_ne F h0 hF)⟩)
  · obtain ⟨f', hf⟩ := h
    have h1 : ∀ᶠ s in 𝓝[≠] t, HasDerivAt f (f' s) s ∧ f' s ≠ 0 ∧ ∀ᶠ v in 𝓝 s, ∃ k : ℤ, f v = k := by
      filter_upwards [hf, nhdsWithin_le_nhds (eventually_eventually_nhds.2 hd)] with s hs hds
      exact ⟨hs.1, hs.2, hds.mono fun v hv => (hv.resolve_left ‹F ∉ Complex.slitPlane›).2⟩
    obtain ⟨s, h2, h3, h4⟩ := h1.exists
    exact absurd (h2.unique ((hasDerivAt_const s (f s)).congr_of_eventuallyEq
      (eventually_const_of_int h2.continuousAt h4))) h3

theorem congr (h : Varies t f) {g : ℂ → ℂ} (hg : ∀ v, g v = f v) : Varies t g :=
  (funext hg : g = f) ▸ h

/-- `c (a + b v²)/(a (c + d v²))`. -/
theorem quadratic_ratio {a b c d : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) (h : b * c + -(a * d) ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, c + d * v ^ 2 ≠ 0) :
    Varies t fun v => c * (a + b * v ^ 2) * (a * (c + d * v ^ 2))⁻¹ := by
  refine (((sq t).comp (g := fun w => (a + b * w) * (c + d * w)⁻¹)
    (g' := fun w => (b * c + -(a * d)) * (c + d * w)⁻¹ ^ 2) (hd.mono fun v hv => ⟨?_,
      mul_ne_zero h (pow_ne_zero _ (inv_ne_zero hv))⟩)).const_mul
        (mul_ne_zero hc (inv_ne_zero ha))).congr fun v => ?_
  · have h1 := ((hasDerivAt_id' (v ^ 2)).const_mul b).const_add a
    have h2 := (((hasDerivAt_id' (v ^ 2)).const_mul d).const_add c).fun_inv hv
    refine (h1.fun_mul h2).congr_deriv ?_
    field_simp
    ring
  · simp only [mul_inv]
    ring

end Varies

/-- `CutThin` over ℂ, for expressions that are defined where `F` is and vary with `x`. -/
theorem cutThin_of_varies {E : Ext ℂ} {x : String} {cs : List Cond} {F : Expr} {es : List Expr}
    (h : ∀ env : String → ℂ,
      (∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env x v) F) → ∀ e ∈ es,
          (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
            (Function.update env x v) e) ∧
          Varies t fun v => evalF (Interp.complex.withExt E)
            (PowerExt.complexWith E) (Function.update env x v) e) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F es := by
  refine cutThin_complex fun env hc t ht e he => ?_
  obtain ⟨hd, f', hf⟩ := h env hc t ht e he
  have h1 : ∀ᶠ s in 𝓝[≠] t, (∀ᶠ v in 𝓝 s, DefinedF (Interp.complex.withExt E)
      (PowerExt.complexWith E) (Function.update env x v) e) ∧ ∀ᶠ v in 𝓝 s,
      HasDerivAt (fun v => evalF (Interp.complex.withExt E)
        (PowerExt.complexWith E) (Function.update env x v) e) (f' v) v ∧ f' v ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 hd),
      eventually_eventually_nhdsWithin.2 hf, self_mem_nhdsWithin] with s hds hs hst
    rw [isOpen_compl_singleton.nhdsWithin_eq hst] at hs
    exact ⟨hds, hs⟩
  refine (h1.frequently.filter_mono nhdsWithin_le_nhds).mono fun s hs =>
    ⟨hs.1, hs.2.mono fun _ h => h.1.continuousAt, f' s, hs.2.self_of_nhds.2, hs.2.self_of_nhds.1⟩

/-- Branch cuts can be left out one after the other. -/
theorem CutThin.cons {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {x : String} {cs : List Cond} {F e : Expr} {es : List Expr} (h1 : CutThin I P x cs F es)
    (h2 : CutThin I P x cs (cutAway F es) [e]) : CutThin I P x cs F (e :: es) :=
  fun env hc t ht => frequently_frequently_nhds.1 ((h1 env hc t ht).mono fun s hs => h2 env hc s hs)

/-- The condition `n ≠ 0` for a parameter `n`. -/
theorem ne_of_condF {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {env : String → 𝕜} {cs : List Cond} (hcs : ∀ c ∈ cs, CondF I P env c) (n : String)
    (h : .ne (.var n) (.int 0) ∈ cs) : env n ≠ 0 := by
  simpa [CondF, DefinedF, evalF] using hcs _ h

/-! ### Parts of the integrand -/

/-- `e` occurs in the expression, outside the body of a binder. -/
def Within (e : Expr) : Expr → Bool
  | .app1 o a => decide (.app1 o a = e) || Within e a
  | .head s a => decide (.head s a = e) || Within e a
  | .fn f a => decide (.fn f a = e) || Within e a
  | .bind s x b a => decide (.bind s x b a = e) || Within e a
  | .app2 o a b => decide (.app2 o a b = e) || Within e a || Within e b
  | .pow a b => decide (.pow a b = e) || Within e a || Within e b
  | .cons a b => Within e a || Within e b
  | .nil => false
  | f => decide (f = e)

/-- Where an expression is defined, so is every part. -/
theorem definedF_within {𝕜 : Type} [Field 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {env : String → 𝕜} {e : Expr} (f : Expr) : Within e f = true →
      (DefinedF I P env f → DefinedF I P env e) ∧
      (DefinedArgsF I P env f → DefinedF I P env e) := by
  induction f with
  | var _ | int _ | const _ =>
    intro h
    obtain rfl := of_decide_eq_true h
    exact ⟨id, fun h => h.elim⟩
  | nil => intro h; simp [Within] at h
  | app1 o a ih =>
    intro h
    simp only [Within, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun hd => ?_, fun h => h.elim⟩
    rcases h with rfl | h
    · exact hd
    · cases o <;> simp only [DefinedF] at hd <;> first | exact (ih h).1 hd | exact (ih h).1 hd.1
  | app2 o a b iha ihb =>
    intro h
    simp only [Within, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun hd => ?_, fun h => h.elim⟩
    rcases h with (rfl | h) | h
    · exact hd
    · cases o <;> simp only [DefinedF] at hd <;> exact (iha h).1 hd.1
    · cases o <;> simp only [DefinedF] at hd <;> first | exact (ihb h).1 hd.2 | exact (ihb h).1 hd.2.1
  | pow a b iha ihb =>
    intro h
    simp only [Within, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun hd => ?_, fun h => h.elim⟩
    rcases h with (rfl | h) | h
    · exact hd
    · exact (iha h).1 hd.1
    · exact (ihb h).1 hd.2.1
  | cons a b iha ihb =>
    intro h
    simp only [Within, Bool.or_eq_true] at h
    exact ⟨fun h => h.elim, fun hd => h.elim (fun h => (iha h).1 hd.1) fun h => (ihb h).2 hd.2⟩
  | head s a ih | fn s a ih =>
    intro h
    simp only [Within, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun hd => ?_, fun h => h.elim⟩
    rcases h with rfl | h
    · exact hd
    · exact (ih h).2 hd.1
  | bind s x b a _ ih =>
    intro h
    simp only [Within, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun hd => ?_, fun h => h.elim⟩
    rcases h with rfl | h
    · exact hd
    · exact (ih h).2 hd.1

/-- `CutThin` over ℂ, for parts of the integrand that vary with `x`. -/
theorem cutThin_within {E : Ext ℂ} {x : String} {cs : List Cond} {F : Expr} {es : List Expr}
    (hw : es.all (Within · F) = true)
    (h : ∀ env : String → ℂ,
      (∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) → ∀ t : ℂ,
      (∀ e, Within e F = true → ∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E)
        (PowerExt.complexWith E) (Function.update env x v) e) → ∀ e ∈ es,
          Varies t fun v => evalF (Interp.complex.withExt E)
            (PowerExt.complexWith E) (Function.update env x v) e) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F es :=
  cutThin_of_varies fun env hc t ht e he =>
    have hF := fun e' (hw : Within e' F = true) => ht.mono fun _ hd => (definedF_within F hw).1 hd
    ⟨hF e (List.all_eq_true.1 hw e he), h env hc t hF e he⟩

/-- A rule off its cuts, in an interpretation in which every power `1/2` is defined where its base is
off the cut. -/
theorem antiderivRecHoldsF_cutAway {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : Interp 𝕜} {P : PowerExt I} {Off : 𝕜 → Prop} (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u)
    {x : String} {cs : List Cond} {F G : Expr} {es : List Expr} {ints : List (String × Expr)}
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F ∧ ∀ e ∈ es,
        DefinedF I P (Function.update env x v) e ∧ Off (evalF I P (Function.update env x v) e)) →
      (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1) (evalF I P (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalF I P (recEnv env (ints.map (·.1)) Φ x v) G)
              (evalF I P (Function.update env x t) F) t) :
    AntiderivRecHoldsF I P x cs (cutAway F es) G ints := by
  intro env hc t ht
  rw [evalF_cutAway]
  exact h env hc t (ht.mono fun v hv => (definedF_cutAway hP F es).1 hv)

theorem antiderivHoldsUnderF_cutAway {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : Interp 𝕜} {P : PowerExt I} {Off : 𝕜 → Prop} (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u)
    {x : String} {cs : List Cond} {F G : Expr} {es : List Expr}
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F ∧ ∀ e ∈ es,
        DefinedF I P (Function.update env x v) e ∧ Off (evalF I P (Function.update env x v) e)) →
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) G) ∧
        HasDerivAt (fun v => evalF I P (Function.update env x v) G)
          (evalF I P (Function.update env x t) F) t) :
    AntiderivHoldsUnderF I P x cs (cutAway F es) G := by
  intro env hc t ht
  rw [evalF_cutAway]
  exact h env hc t (ht.mono fun v hv => (definedF_cutAway hP F es).1 hv)

theorem half_real {E : Ext ℝ} (u : ℝ) : (PowerExt.realWith E).powDefined u (1 / 2) ↔ 0 < u :=
  or_iff_left fun h => h.2.elim one_half_ne_int

theorem half_complex {E : Ext ℂ} (u : ℂ) :
    (PowerExt.complexWith E).powDefined u (1 / 2) ↔ u ∈ Complex.slitPlane :=
  or_iff_left fun h => h.2.elim one_half_ne_int

/-- Where `1/u` is defined over ℝ, `u` is not zero. -/
theorem ne_zero_of_definedF_inv_real {E : Ext ℝ} {env : String → ℝ} {x : String} {t : ℝ} (a : Expr)
    (h : ∀ᶠ v in 𝓝 t, DefinedF (Interp.real.withExt E) (PowerExt.realWith E)
      (Function.update env x v) (.pow a (.int (-1)))) :
    ∀ᶠ v in 𝓝 t, evalF (Interp.real.withExt E) (PowerExt.realWith E)
        (Function.update env x v) a ≠ 0 :=
  h.mono fun v hv => by
    have := hv.2.2
    simp [evalF] at this
    exact (PowerCalc.realWith E).ne_of_closed_neg_one this

end OSR.Toolkit
