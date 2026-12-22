module

public import OSR.Toolkit.General
public import OSR.Toolkit.HeadFree

@[expose] public section

/-!
# Substitutions with a factor `√(cos² w) / cos w`, over ℝ

The factor is a function `k` of the sign `|T w| / T w`, for `w = a + b x` and `T = cos` or
`T = sin`. It is constant between the zeros of `T w`. Where `F` is defined at these zeros, the rule leaves them out
(`trig_away`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {x N a b : String} {cs : List Cond} {F H g κe : Expr}

theorem abs_div_eventually {S : ℝ → ℝ} {t : ℝ} (hS : ContinuousAt S t) (h₀ : S t ≠ 0) :
    ∀ᶠ v in 𝓝 t, |S v| * (S v)⁻¹ = |S t| * (S t)⁻¹ := by
  rcases lt_or_gt_of_ne h₀ with h₁ | h₁
  · filter_upwards [hS.eventually_lt_const h₁] with v hv
    rw [abs_of_neg hv, abs_of_neg h₁, neg_mul, neg_mul, mul_inv_cancel₀ hv.ne, mul_inv_cancel₀ h₀]
  · filter_upwards [hS.eventually_const_lt h₁] with v hv
    rw [abs_of_pos hv, abs_of_pos h₁, mul_inv_cancel₀ hv.ne', mul_inv_cancel₀ h₀]

/-- `T = sin` or `T = cos`, as the operation `o`. -/
structure TrigFactor (o : Op1) (T T' : ℝ → ℝ) : Prop where
  deriv : ∀ u, HasDerivAt T (T' u) u
  deriv_ne : ∀ u, T u = 0 → T' u ≠ 0
  eval : ∀ A e, evalF Interp.real PowerExt.real A (.app1 o e) =
    T (evalF Interp.real PowerExt.real A e)
  defined : ∀ A e, DefinedF Interp.real PowerExt.real A e →
    DefinedF Interp.real PowerExt.real A (.app1 o e)
  free : ∀ e, headFree (.app1 o e) = headFree e

theorem TrigFactor.cos : TrigFactor .cos Real.cos fun u => -Real.sin u where
  deriv := Real.hasDerivAt_cos
  deriv_ne u h h' := by
    have := Real.sin_sq_add_cos_sq u
    rw [h, neg_eq_zero.1 h'] at this
    norm_num at this
  eval _ _ := rfl
  defined _ _ h := h
  free _ := rfl

theorem TrigFactor.sin : TrigFactor .sin Real.sin Real.cos where
  deriv := Real.hasDerivAt_sin
  deriv_ne u h h' := by
    have := Real.sin_sq_add_cos_sq u
    rw [h, h'] at this
    norm_num at this
  eval _ _ := rfl
  defined _ _ h := h
  free _ := rfl

variable {o : Op1} {T T' : ℝ → ℝ}

/-- What `trig_near` and `trig_away` need at a point `v`. -/
def TrigPoint (x N : String) (F H g κe : Expr) (env : String → ℝ) (k y : ℝ → ℝ) (s v : ℝ) :
    Prop :=
  (DefinedF Interp.real PowerExt.real (Function.update env x v) g ∧
    evalF Interp.real PowerExt.real (Function.update env x v) g = y v) ∧
  (∀ E, Off env E x N → E x = v → DefinedF Interp.real PowerExt.real E κe ∧
    evalF Interp.real PowerExt.real E κe = k (|s| * s⁻¹)) ∧
  DefinedF Interp.real PowerExt.real (Function.update env x (y v)) H ∧
  ∃ y', HasStrictDerivAt y y' v ∧ y' ≠ 0 ∧
    evalF Interp.real PowerExt.real (Function.update env x v) F =
      k (|s| * s⁻¹) * (evalF Interp.real PowerExt.real (Function.update env x (y v)) H * y')

/-- A rule with the factor `k (|T w| / T w)`, where `T w ≠ 0` wherever `F` is defined. -/
theorem trig_near (A : TrigFactor o T T') (hN : N ≠ x)
    (h : ∀ env : String → ℝ, (∀ c ∈ cs, CondF Interp.real PowerExt.real env c) →
      ∃ k y : ℝ → ℝ, ∀ v : ℝ,
        DefinedF Interp.real PowerExt.real (Function.update env x v) F →
          T (env a + env b * v) ≠ 0 ∧ TrigPoint x N F H g κe env k y (T (env a + env b * v)) v) :
    AntiderivSubstHoldsF Interp.real PowerExt.real x cs F (.app2 .mul κe (.var N)) [(N, H)]
      [(N, g)] :=
  antiderivSubstHoldsF_local hN fun env hc =>
    let ⟨k, y, h⟩ := h env hc
    ⟨fun v => k (|T (env a + env b * v)| * (T (env a + env b * v))⁻¹), y, fun t hF =>
      ⟨(abs_div_eventually (S := fun v => T (env a + env b * v))
        ((A.deriv _).comp t (((hasDerivAt_id t).const_mul (env b)).const_add (env a))).continuousAt
        (h t hF.self_of_nhds).1).mono fun v hv => congrArg k hv, hF.mono fun v hv => (h v hv).2⟩⟩

/-- A rule with the factor `k (|T w| / T w)` that leaves out the zeros of `T w`, `w = a + b x`. -/
theorem trig_away (A : TrigFactor o T T') (hN : N ≠ x) (ha : a ≠ x) (hb : b ≠ x)
    (h : ∀ env : String → ℝ, (∀ c ∈ cs, CondF Interp.real PowerExt.real env c) → env b ≠ 0 ∧
      ∃ k y : ℝ → ℝ, ∀ v : ℝ, T (env a + env b * v) ≠ 0 →
        DefinedF Interp.real PowerExt.real (Function.update env x v) F →
          TrigPoint x N F H g κe env k y (T (env a + env b * v)) v) :
    ExcludedIsolatedF Interp.real PowerExt.real x cs F
        [.app1 o (.app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] ∧
      AntiderivSubstHoldsF Interp.real PowerExt.real x cs
        (away F [.app1 o (.app2 .add (.var a) (.app2 .mul (.var b) (.var x)))])
        (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  have hw : ∀ (env : String → ℝ) (v : ℝ), evalF Interp.real PowerExt.real (Function.update env x v)
      (.app1 o (.app2 .add (.var a) (.app2 .mul (.var b) (.var x)))) =
        T (env a + env b * v) := fun env v => by
    rw [A.eval]
    simp only [evalF, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
  refine ⟨fun env hc t _ e he => ?_, trig_near (a := a) (b := b) A hN fun env hc => ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    have := Toolkit.eventually_ne_zero_of_hasDerivAt ((A.deriv (env a + env b * t)).comp t
      (((hasDerivAt_id t).const_mul (env b)).const_add (env a))) fun h₀ =>
        mul_ne_zero (A.deriv_ne _ h₀) (by simpa using (h env hc).1)
    exact this.mono fun v hv => ⟨A.defined _ _ ⟨trivial, trivial, trivial⟩, hw env v ▸ hv⟩
  · obtain ⟨-, k, y, h⟩ := h env hc
    refine ⟨k, y, fun v hF => ?_⟩
    obtain ⟨h₁, h₂⟩ := (definedF_away _ _ _ _ _).1 hF
    have h₀ := (h₂ _ (List.mem_singleton_self _)).2
    rw [hw] at h₀
    obtain ⟨p₁, p₂, p₃, p₄⟩ := h v h₀ h₁
    refine ⟨h₀, p₁, p₂, p₃, ?_⟩
    rw [evalF_away]
    exact p₄

/-- `trig_away` for a rule read with every open part. -/
theorem trig_away_withExt (E : Ext ℝ) (A : TrigFactor o T T') (hN : N ≠ x) (ha : a ≠ x) (hb : b ≠ x)
    (free : (cs.all headFreeCond && headFree F && headFree H && headFree g && headFree κe) = true)
    (h : ∀ env : String → ℝ, (∀ c ∈ cs, CondF Interp.real PowerExt.real env c) → env b ≠ 0 ∧
      ∃ k y : ℝ → ℝ, ∀ v : ℝ, T (env a + env b * v) ≠ 0 →
        DefinedF Interp.real PowerExt.real (Function.update env x v) F →
          TrigPoint x N F H g κe env k y (T (env a + env b * v)) v) :
    ExcludedIsolatedF (Interp.real.withExt E) (PowerExt.realWith E) x cs F
        [.app1 o (.app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] ∧
      AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) x cs
        (away F [.app1 o (.app2 .add (.var a) (.app2 .mul (.var b) (.var x)))])
        (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  simp only [Bool.and_eq_true] at free
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := free
  exact away_withExt E h₁ h₂ h₃ h₄ h₅ ((A.free _).trans rfl) (trig_away A hN ha hb h)

/-- `antiderivSubstHoldsF_sign` for a rule that leaves out `x = 0`, read with every open part. -/
theorem sign_away_withExt (E : Ext ℝ) (hN : N ≠ x)
    (free : (cs.all headFreeCond && headFree F && headFree H && headFree g && headFree κe) = true)
    (h : ∀ env : String → ℝ, (∀ c ∈ cs, CondF Interp.real PowerExt.real env c) →
      ∃ (C : ℝ) (y : ℝ → ℝ), ∀ v : ℝ, v ≠ 0 →
        DefinedF Interp.real PowerExt.real (Function.update env x v) F →
          TrigPoint x N F H g κe env (C * ·) y v v) :
    ExcludedIsolatedF (Interp.real.withExt E) (PowerExt.realWith E) x cs F [.var x] ∧
      AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) x cs (away F [.var x])
        (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  simp only [Bool.and_eq_true] at free
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := free
  refine away_withExt E h₁ h₂ h₃ h₄ h₅ rfl ⟨fun env _ t _ e he => ?_,
    antiderivSubstHoldsF_sign hN fun env hc => ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    have : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
      by_cases ht : t = 0
      · subst ht
        exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds ht)
    refine this.mono fun v hv => ⟨trivial, ?_⟩
    simpa only [evalF, Function.update_self] using hv
  · obtain ⟨C, y, h⟩ := h env hc
    refine ⟨C, y, fun v hF => ?_⟩
    obtain ⟨h₁, h₂⟩ := (definedF_away _ _ _ _ _).1 hF.self_of_nhds
    have h₀ := (h₂ _ (List.mem_singleton_self _)).2
    simp only [evalF, Function.update_self] at h₀
    obtain ⟨p₁, p₂, p₃, p₄⟩ := h v h₀ h₁
    refine ⟨h₀, p₁, p₂, p₃, ?_⟩
    rw [evalF_away]
    exact p₄

/-! ### Values of the factor -/

namespace RealRule

variable {X Y c s δ σ : ℝ}

/-- `1 ± s` with `s = sin w` and `c = cos w`. -/
theorem unit_pos (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) :
    0 < 1 + s ∧ 0 < 1 + -1 * s ∧ (1 + s) * (1 + -1 * s) = c ^ 2 := by
  have hc₂ : 0 < c ^ 2 := by positivity
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one s).1 (by linarith))
  exact ⟨by linarith, by linarith, by linear_combination -h⟩

/-- `1 ± n s / d` with `d² = n²`. -/
theorem ratio_pos {n d : ℝ} (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) (hd : d ≠ 0)
    (he : d ^ 2 + -1 * n ^ 2 = 0) :
    0 < 1 + n * d⁻¹ * s ∧ 0 < 1 + -1 * n * d⁻¹ * s ∧
      (1 + n * d⁻¹ * s) * (1 + -1 * n * d⁻¹ * s) = c ^ 2 := by
  have hδ : (n * d⁻¹) ^ 2 = 1 := by
    field_simp
    linarith
  obtain ⟨h₁, h₂, h₃⟩ := unit_pos (s := n * d⁻¹ * s) hc
    (by linear_combination h + s ^ 2 * hδ)
  exact ⟨h₁, by linarith, by linear_combination h₃⟩

/-- `a ± b s` with `a² = b²`, where the first is positive. -/
theorem sum_pos {a b : ℝ} (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) (ha : a ≠ 0)
    (he : a ^ 2 + -1 * b ^ 2 = 0) (hX : 0 < a + b * s) :
    0 < a ∧ 0 < a + -1 * b * s ∧ (a + b * s) * (a + -1 * b * s) = (a * c) ^ 2 := by
  have e : (a + b * s) * (a + -1 * b * s) = (a * c) ^ 2 := by
    linear_combination s ^ 2 * he - a ^ 2 * h
  have hY : 0 < a + -1 * b * s := (mul_pos_iff_of_pos_left hX).1 (by
    rw [e]
    positivity)
  exact ⟨by linarith, hY, e⟩

theorem sqrt_pair (hX : 0 < X) (h : X * Y = c ^ 2) : √X * √Y = |c| := by
  rw [← Real.sqrt_mul hX.le, h, Real.sqrt_sq_eq_abs]

theorem rpow_pair (hX : 0 < X) (hY : 0 < Y) (h : X * Y = c ^ 2) (q : ℝ) :
    X ^ q * Y ^ q = |c| ^ (2 * q) := by
  rw [← Real.mul_rpow hX.le hY.le, h, ← sq_abs, Real.rpow_mul (abs_nonneg c), Real.rpow_two]

/-- `X ^ (m + (p - 1) / 2) Y ^ ((p - 1) / 2) = X ^ m |c| ^ (p - 1)`. -/
theorem rpow_shift (hX : 0 < X) (hY : 0 < Y) (hc : c ≠ 0) (h : X * Y = c ^ 2) (m p : ℝ) :
    X ^ (m + (p + -1) * 2⁻¹) * Y ^ ((p + -1) * 2⁻¹) = X ^ m * (|c| ^ p * |c|⁻¹) := by
  rw [Real.rpow_add hX, mul_assoc, rpow_pair hX hY h, show 2 * ((p + -1) * 2⁻¹) = p + -1 by ring,
    Real.rpow_add (abs_pos.2 hc), Real.rpow_neg_one]

theorem rpow_half_add_one (hX : 0 < X) (hY : 0 < Y) (hc : c ≠ 0) (h : X * Y = c ^ 2) (p : ℝ) :
    X ^ ((p + 1) * 2⁻¹) * Y ^ ((p + 1) * 2⁻¹) = |c| ^ p * |c| := by
  rw [rpow_pair hX hY h, show 2 * ((p + 1) * 2⁻¹) = p + 1 by ring,
    Real.rpow_add (abs_pos.2 hc), Real.rpow_one]

theorem rpow_half_sub_one (hX : 0 < X) (hY : 0 < Y) (hc : c ≠ 0) (h : X * Y = c ^ 2) (p : ℝ) :
    X ^ ((p + -1) * 2⁻¹) * Y ^ ((p + -1) * 2⁻¹) = |c| ^ p * |c|⁻¹ := by
  have := rpow_shift hX hY hc h 0 p
  rwa [zero_add, Real.rpow_zero, one_mul] at this

theorem half_sub_not_int {p : ℝ} (h : ∃ k : ℤ, p + -1 * 2⁻¹ = k) : ¬ ∃ k : ℤ, p = k :=
  half_not_int (h.imp' (· + 1) fun k hk => by
    push_cast
    linarith)

theorem rpow_even {u p : ℝ} (h : ∃ k : ℤ, p * 2⁻¹ = k) : u ^ p = |u| ^ p := by
  obtain ⟨k, h⟩ := h
  rw [show p = ((2 * k : ℤ) : ℝ) by push_cast; linarith, Real.rpow_intCast, Real.rpow_intCast,
    (even_two_mul k).zpow_abs]

theorem sum_pos_of_nonneg {a b : ℝ} (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) (ha : a ≠ 0)
    (he : a ^ 2 + -1 * b ^ 2 = 0) (hX : 0 ≤ a + b * s) : 0 < a + b * s := by
  refine lt_of_le_of_ne hX fun h₀ => pow_ne_zero 2 (mul_ne_zero ha hc) ?_
  rw [show (a * c) ^ 2 = (a + b * s) * (a + -1 * b * s) by
    linear_combination a ^ 2 * h - s ^ 2 * he, ← h₀, zero_mul]

/-- `1 + tan² w`. -/
theorem one_add_ratio_sq (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) :
    1 + (s * c⁻¹) ^ 2 = (|c| ^ 2)⁻¹ := by
  rw [sq_abs, mul_pow, inv_pow]
  field_simp
  linarith

theorem hasStrictDerivAt_tan_line {a b v : ℝ} (h : Real.cos (a + b * v) ≠ 0) :
    HasStrictDerivAt (fun w => Real.sin (a + b * w) * (Real.cos (a + b * w))⁻¹)
      ((Real.cos (a + b * v) ^ 2)⁻¹ * b) v := by
  have := (Real.hasStrictDerivAt_tan h).comp v (((hasStrictDerivAt_id v).const_mul b).const_add a)
  refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun w => ?_)
  exact Real.tan_eq_sin_div_cos _

theorem sqrt_shift (hX : 0 < X) (m : ℝ) : X ^ (m + -1 * 2⁻¹) = X ^ m * (√X)⁻¹ := by
  rw [Real.rpow_add hX, neg_one_mul, Real.rpow_neg hX.le, Real.sqrt_eq_rpow, one_div]

/-- The sign `σ` of `c`. -/
theorem exists_sign (hc : c ≠ 0) :
    ∃ σ, |c| * c⁻¹ = σ ∧ c = σ * |c| ∧ σ ^ 2 = 1 ∧ σ ≠ 0 := by
  have hc' := abs_ne_zero.2 hc
  have h₂ : (|c| * c⁻¹) ^ 2 = 1 := by
    rw [mul_pow, sq_abs, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hc)]
  refine ⟨_, rfl, ?_, h₂, fun h => by norm_num [h] at h₂⟩
  rw [mul_right_comm, ← sq, sq_abs, sq, mul_inv_cancel_right₀ hc]

/-- Powers of `g c` with `c = σ |c|`. -/
theorem signed {g p : ℝ} (hg : g ≠ 0) (hc : c ≠ 0) (hσ : c = σ * |c|) (hσ₀ : σ ≠ 0)
    (h : 0 < g * c ∨ g * c ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (g * c) ^ p = (g * σ) ^ p * |c| ^ p ∧
    (g * c) ^ (p + 1) = (g * σ) ^ p * (g * σ) * (|c| ^ p * |c|) ∧
    (g * c) ^ (p + -1) = (g * σ) ^ p * (g * σ)⁻¹ * (|c| ^ p * |c|⁻¹) ∧
    (g * σ) ^ (p + 1) = (g * σ) ^ p * (g * σ) ∧
    (g * σ) ^ (p + -1) = (g * σ) ^ p * (g * σ)⁻¹ ∧
    (0 < g * c ∨ g * c ≠ 0 ∧ ∃ k : ℤ, p + 1 = k) ∧
    (0 < g * c ∨ g * c ≠ 0 ∧ ∃ k : ℤ, p + -1 = k) ∧ (g * σ) ^ p ≠ 0 ∧ |c| ^ p ≠ 0 := by
  have hc' := abs_pos.2 hc
  have hs := mul_ne_zero hg hσ₀
  have e : g * c = g * σ * |c| := by rw [mul_assoc, ← hσ]
  have h₁ : ∀ q : ℝ, |c| ^ q * |c| = |c| ^ (q + 1) := fun q => by
    rw [Real.rpow_add hc', Real.rpow_one]
  have h₂ : (∃ k : ℤ, p = k) ∨ 0 < g * σ := h.symm.imp (fun h => h.2) fun h => by
    rw [e] at h
    exact (mul_pos_iff_of_pos_right hc').1 h
  have k₁ : (g * σ) ^ (p + 1) = (g * σ) ^ p * (g * σ) := Real.rpow_add_one hs p
  have k₂ : (g * σ) ^ (p + -1) = (g * σ) ^ p * (g * σ)⁻¹ := by
    rw [← sub_eq_add_neg, Real.rpow_sub_one hs, div_eq_mul_inv]
  have h₃ : (∃ k : ℤ, p + 1 = k) ∨ 0 < g * σ := h₂.imp_left fun ⟨k, h⟩ => ⟨k + 1, by
    rw [h]
    push_cast
    rfl⟩
  have h₄ : (∃ k : ℤ, p + -1 = k) ∨ 0 < g * σ := h₂.imp_left fun ⟨k, h⟩ => ⟨k + -1, by
    rw [h]
    push_cast
    rfl⟩
  refine ⟨e ▸ mul_base h₂ hc', ?_, ?_, k₁, k₂, ?_, ?_, rpow_ne h₂ hs, (Real.rpow_pos_of_pos hc' p).ne'⟩
  · rw [e, mul_base h₃ hc', k₁, h₁]
  · rw [e, mul_base h₄ hc', k₂, Real.rpow_add hc' p, Real.rpow_neg_one]
  · exact h.imp_right fun h' => ⟨h'.1, h'.2.imp' (· + 1) fun k hk => by rw [hk]; push_cast; rfl⟩
  · exact h.imp_right fun h' => ⟨h'.1, h'.2.imp' (· + -1) fun k hk => by rw [hk]; push_cast; rfl⟩

theorem hasStrictDerivAt_artanh {z : ℝ} (h₁ : -1 < z) (h₂ : z < 1) :
    HasStrictDerivAt Real.artanh (1 - z ^ 2)⁻¹ z := by
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun u => (1 - u ^ 2)⁻¹) ?_ ?_
  · filter_upwards [Ioo_mem_nhds h₁ h₂] with u hu
    simpa using Toolkit.hasDerivAt_artanh_of_mem hu.1 hu.2
  · exact (continuousAt_const.sub (continuousAt_id.pow 2)).inv₀ (by
      have : 0 < 1 - z ^ 2 := by nlinarith [mul_pos (neg_lt_iff_pos_add'.1 h₁) (sub_pos.2 h₂)]
      exact this.ne')

theorem hasStrictDerivAt_sin_line (a b v : ℝ) :
    HasStrictDerivAt (fun w => Real.sin (a + b * w)) (Real.cos (a + b * v) * b) v :=
  ((Real.hasStrictDerivAt_sin _).comp v (((hasStrictDerivAt_id v).const_mul b).const_add
    a)).congr_deriv (by simp)

end RealRule

end OSR.FractionalPower
