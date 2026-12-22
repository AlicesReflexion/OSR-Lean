module

public import OSR.Toolkit.LocalFactor

@[expose] public section

/-!
# Substitutions `y = c x ^ n` and `y = ln (c x ^ n)`

Rubi substitutes `y = c x ^ n` in `∫ (e x) ^ m f(ln (c x ^ n)) dx`, and takes the factor
`(e x) ^ (m + 1) / (e n (c x ^ n) ^ ((m + 1) / n))` out. Its derivative is `0`, so it is constant
near each point.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x N : String} {cs : List Cond}
  {F H g κe : Expr}

theorem eventually_const_of_deriv {κ : 𝕜 → 𝕜} {t : 𝕜} (h : ∀ᶠ v in 𝓝 t, HasDerivAt κ 0 v) :
    ∀ᶠ v in 𝓝 t, κ v = κ t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Metric.ball_mem_nhds t hr] with v hv
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected
    (fun w hw => (h w hw).differentiableAt.differentiableWithinAt) (fun w hw => (h w hw).deriv) hv
    (Metric.mem_ball_self hr)

/-- `antiderivSubstHoldsF_local` for a factor with derivative `0`. -/
theorem antiderivSubstHoldsF_deriv (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ κ y : 𝕜 → 𝕜, ∀ v : 𝕜,
      DefinedF I P (Function.update env x v) F → HasDerivAt κ 0 v ∧
        (DefinedF I P (Function.update env x v) g ∧ evalF I P (Function.update env x v) g = y v) ∧
        (∀ E, Off env E x N → E x = v → DefinedF I P E κe ∧ evalF I P E κe = κ v) ∧
        DefinedF I P (Function.update env x (y v)) H ∧
        ∃ y', HasStrictDerivAt y y' v ∧ y' ≠ 0 ∧ evalF I P (Function.update env x v) F =
          κ v * (evalF I P (Function.update env x (y v)) H * y')) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] :=
  antiderivSubstHoldsF_local hN fun env hc =>
    let ⟨κ, y, h⟩ := h env hc
    ⟨κ, y, fun _ hF => ⟨eventually_const_of_deriv (hF.mono fun v hv => (h v hv).1),
      hF.mono fun v hv => (h v hv).2⟩⟩

variable (I P) in
/-- Powers of a base that has a logarithm. -/
structure LogPower : Prop where
  defined : ∀ u q, I.lnDefined u → P.powDefined u q
  exp_ln : ∀ u q, I.lnDefined u → P.pow u q = I.exp (q * I.ln u)

theorem LogPower.real : LogPower Interp.real PowerExt.real :=
  ⟨fun _ _ h => .inl h, fun _ _ h => by
    change _ ^ _ = Real.exp (_ * Real.log _)
    rw [Real.rpow_def_of_pos h, mul_comm]⟩

variable (K : PowerCalc I P) (LC : LogCalc I) (LP : LogPower I P) (G : PowerAlg I P)
  {c n r C v : 𝕜} {M : 𝕜 → 𝕜}
  {env : String → 𝕜} {F₁ H₁ : Expr}
include K

theorem hasStrictDerivAt_mul_pow (hv : P.powDefined v n) (c : 𝕜) :
    HasStrictDerivAt (fun w => c * P.pow w n) (n * (c * P.pow v n) * v⁻¹) v := by
  have h0 := K.ne_zero _ _ hv
  have hp : ∀ w, w ≠ 0 → P.pow w (n - 1) = P.pow w n * w⁻¹ := fun w hw => by
    have := K.pow_add_int w n (-1) hw
    rwa [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, zpow_neg_one] at this
  have h1 : ∀ᶠ w in 𝓝 v, HasDerivAt (fun w => c * P.pow w n) (n * (c * P.pow w n) * w⁻¹) w := by
    filter_upwards [K.defined_nhds _ _ hv] with w hw
    have := (K.deriv w n hw).const_mul c
    rw [hp w (K.ne_zero _ _ hw)] at this
    exact this.congr_deriv (by ring)
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt h1 ?_
  have := h1.self_of_nhds.continuousAt
  exact (continuousAt_const.mul this).mul (continuousAt_inv₀ h0)

include LP G

/-- `M / (C (c v ^ n) ^ r)` has derivative `0` if `M' = r n M / v`. -/
theorem hasDerivAt_weight (hv : P.powDefined v n) (hw : I.lnDefined (c * P.pow v n))
    (hM : HasDerivAt M (r * n * v⁻¹ * M v) v) :
    HasDerivAt (fun w => M w * (C * P.pow (c * P.pow w n) r)⁻¹) 0 v := by
  have hw0 := K.ne_zero _ _ (LP.defined _ 0 hw)
  have hd := LP.defined _ r hw
  have h1 := (K.deriv _ _ hd).comp v (hasStrictDerivAt_mul_pow K hv c).hasDerivAt
  have h0 := G.ne_zero _ _ hd
  by_cases hC : C = 0
  · simpa [hC] using hasDerivAt_const v (0 : 𝕜)
  have h2 := hM.mul ((h1.const_mul C).inv (mul_ne_zero hC h0))
  refine h2.congr_deriv ?_
  have hp := K.pow_add_int (c * P.pow v n) r (-1) hw0
  rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, zpow_neg_one] at hp
  simp only [Function.comp_apply, hp]
  have := K.ne_zero _ _ hv
  change _ * (C * P.pow (c * P.pow v n) r)⁻¹ + M v * (-_ / (C * P.pow (c * P.pow v n) r) ^ 2) = 0
  generalize P.pow (c * P.pow v n) r = R at *
  generalize c * P.pow v n = W at *
  field_simp
  ring

/-! ### The rules -/

/-- `c x ^ n`. -/
abbrev powerArg (x c n : String) : Expr := .app2 .mul (.var c) (.pow (.var x) (.var n))

/-- `1 / n`. -/
abbrev inverseVar (n : String) : Expr := .pow (.var n) (.int (-1))

variable {e₀ c₀ n₀ m₀ : String}

omit LP G in
theorem power_arg (hn : n₀ ≠ x) (hc : c₀ ≠ x) (ho : (Expr.app1 .ln (powerArg x c₀ n₀)).occurs F₁ = true)
    (hF : DefinedF I P (Function.update env x v) F₁) :
    P.powDefined v (env n₀) ∧ I.lnDefined (env c₀ * P.pow v (env n₀)) := by
  obtain ⟨⟨-, -, -, h⟩, h'⟩ := (definedF_of_occurs rfl F₁ ho).1 hF
  simp only [evalF, Function.update_self, Function.update_of_ne hn, Function.update_of_ne hc] at h h'
  refine ⟨?_, h'⟩
  rcases h with h | h
  · exact absurd h.1 (by simp [Expr.closed])
  · exact h

omit LP G in
theorem inv_term {A : String → 𝕜} {e : Expr} (hd : DefinedF I P A e) (h0 : evalF I P A e ≠ 0) :
    DefinedF I P A (.pow e (.int (-1))) ∧ evalF I P A (.pow e (.int (-1))) = (evalF I P A e)⁻¹ := by
  have h : evalF I P A (.int (-1)) = ((-1 : ℤ) : 𝕜) := rfl
  refine ⟨⟨hd, trivial, .inr ?_⟩, ?_⟩
  · rw [h]
    exact K.int_defined _ _ h0
  · rw [show evalF I P A (.pow e (.int (-1))) = P.pow (evalF I P A e) ((-1 : ℤ) : 𝕜) from rfl,
      K.pow_int, zpow_neg_one]

omit G in
/-- The factor `(C (c x ^ n) ^ r)⁻¹`. -/
theorem weight_term {A : String → 𝕜} {Ce re : Expr} (hx : A x = v) (hc : A c₀ = c) (hn : A n₀ = n)
    (hC : DefinedF I P A Ce ∧ evalF I P A Ce = C) (hC0 : C ≠ 0)
    (hr : DefinedF I P A re ∧ evalF I P A re = r) (hv : P.powDefined v n)
    (hw : I.lnDefined (c * P.pow v n)) (h0 : P.pow (c * P.pow v n) r ≠ 0) :
    DefinedF I P A (.pow (.app2 .mul Ce (.pow (powerArg x c₀ n₀) re)) (.int (-1))) ∧
      evalF I P A (.pow (.app2 .mul Ce (.pow (powerArg x c₀ n₀) re)) (.int (-1))) =
        (C * P.pow (c * P.pow v n) r)⁻¹ := by
  have e₁ : evalF I P A (powerArg x c₀ n₀) = c * P.pow v n := by simp only [evalF, hx, hc, hn]
  have e₂ : evalF I P A (.app2 .mul Ce (.pow (powerArg x c₀ n₀) re)) =
      C * P.pow (c * P.pow v n) r := by
    rw [← hC.2, ← hr.2, ← e₁]; rfl
  have := inv_term K (A := A) (e := .app2 .mul Ce (.pow (powerArg x c₀ n₀) re))
    ⟨hC.1, ⟨trivial, trivial, trivial, .inr (by simpa only [evalF, hx, hn] using hv)⟩, hr.1,
      .inr (by rw [e₁, hr.2]; exact LP.defined _ _ hw)⟩ (e₂ ▸ mul_ne_zero hC0 h0)
  rwa [e₂] at this

omit LP G in
/-- `x ^ (r - 1)`. -/
theorem lowered_term {A : String → 𝕜} {re : Expr} (hr : DefinedF I P A re ∧ evalF I P A re = r)
    (hd : P.powDefined (A x) r) :
    DefinedF I P A (.pow (.var x) (.app2 .add re (.app2 .mul (.int (-1)) (.int 1)))) ∧
      evalF I P A (.pow (.var x) (.app2 .add re (.app2 .mul (.int (-1)) (.int 1)))) =
        P.pow (A x) r * (A x)⁻¹ := by
  have h : evalF I P A (.app2 .add re (.app2 .mul (.int (-1)) (.int 1))) = r + ((-1 : ℤ) : 𝕜) := by
    rw [show evalF I P A (.app2 .add re (.app2 .mul (.int (-1)) (.int 1))) =
      evalF I P A re + ((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜) from rfl, hr.2, Int.cast_one, mul_one]
  refine ⟨⟨trivial, ⟨hr.1, trivial, trivial⟩, .inr ?_⟩, ?_⟩
  · rw [h]
    exact K.shift_defined _ _ _ hd
  · rw [show ∀ u, evalF I P A (.pow (.var x) u) = P.pow (A x) (evalF I P A u) from fun _ => rfl, h,
      K.pow_add_int _ _ _ (K.ne_zero _ _ hd), zpow_neg_one]

variable {Me Ce re : Expr}

variable (I P) in
/-- `F = M'(x) f` and `r n M / x = M'`, where the rule takes the factor `M / (C (c x ^ n) ^ r)`
out. -/
structure Weight (env : String → 𝕜) (x N c₀ n₀ : String) (F F₁ Me Ce re : Expr) (C r : 𝕜)
    (M : 𝕜 → 𝕜) : Prop where
  c_ne : env c₀ ≠ 0
  n_ne : env n₀ ≠ 0
  C_ne : C ≠ 0
  coefficient : ∀ E, Off env E x N → DefinedF I P E Ce ∧ evalF I P E Ce = C
  exponent : ∀ E : String → 𝕜, (∀ m, m ≠ x → m ≠ N → E m = env m) →
    DefinedF I P E re ∧ evalF I P E re = r
  at_point : ∀ v, v ≠ 0 → DefinedF I P (Function.update env x v) F →
    HasDerivAt M (r * env n₀ * v⁻¹ * M v) v ∧
    (∀ E, Off env E x N → E x = v → DefinedF I P E Me ∧ evalF I P E Me = M v) ∧
    evalF I P (Function.update env x v) F =
      M v * (env n₀ * v⁻¹ * C⁻¹) * evalF I P (Function.update env x v) F₁

/-- `y = c x ^ n` in an integrand that contains `ln (c x ^ n)`. -/
theorem Weight.power (hN : N ≠ x) (hc : c₀ ≠ x) (hn : n₀ ≠ x) (hc' : c₀ ≠ N) (hn' : n₀ ≠ N)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) →
      ∃ C r M, Weight I P env x N c₀ n₀ F F₁ Me Ce re C r M)
    (hF₁ : ∀ A, DefinedF I P A F → DefinedF I P A F₁)
    (ho : (Expr.app1 .ln (powerArg x c₀ n₀)).occurs F₁ = true)
    (hA : ∀ A B : String → 𝕜, (∀ m, m ≠ x → B m = A m) →
      Agree I P A B (.app1 .ln (powerArg x c₀ n₀)) (.app1 .ln (.var x)) → Agree I P A B F₁ H₁) :
    AntiderivSubstHoldsF I P x cs F
      (.app2 .mul (.app2 .mul Me (.pow (.app2 .mul Ce (.pow (powerArg x c₀ n₀) re)) (.int (-1))))
        (.var N))
      [(N, .app2 .mul (.pow (.var x) (.app2 .add re (.app2 .mul (.int (-1)) (.int 1)))) H₁)]
      [(N, powerArg x c₀ n₀)] := by
  refine antiderivSubstHoldsF_deriv hN fun env hcs => ?_
  obtain ⟨C, r, M, h⟩ := h env hcs
  refine ⟨fun w => M w * (C * P.pow (env c₀ * P.pow w (env n₀)) r)⁻¹,
    fun w => env c₀ * P.pow w (env n₀), fun v hF => ?_⟩
  obtain ⟨hv, hw⟩ := power_arg K hn hc ho (hF₁ _ hF)
  have hv0 := K.ne_zero _ _ hv
  have hd := LP.defined _ r hw
  have hW0 := K.ne_zero _ _ hd
  have hR := G.ne_zero _ _ hd
  obtain ⟨hM, hMe, eF⟩ := h.at_point v hv0 hF
  obtain ⟨hH, eH⟩ := hA (Function.update env x v) (Function.update env x (env c₀ * P.pow v (env n₀)))
    (fun m h => by rw [Function.update_of_ne h, Function.update_of_ne h])
    (fun _ => ⟨⟨trivial, by simpa only [evalF, Function.update_self] using hw⟩, by
      simp only [evalF, Function.update_self, Function.update_of_ne hn, Function.update_of_ne hc]⟩)
    (hF₁ _ hF)
  have hp := lowered_term K (x := x) (A := Function.update env x (env c₀ * P.pow v (env n₀)))
    (h.exponent _ fun _ h _ => Function.update_of_ne h ..)
    (by rw [Function.update_self]; exact hd)
  refine ⟨hasDerivAt_weight K LP G hv hw hM, ⟨⟨trivial, trivial, trivial, .inr ?_⟩, ?_⟩,
    fun E hE hx => ?_, ⟨hp.1, hH⟩, _, hasStrictDerivAt_mul_pow K hv (env c₀),
    mul_ne_zero (mul_ne_zero h.n_ne hW0) (inv_ne_zero hv0), ?_⟩
  · simpa only [evalF, Function.update_self, Function.update_of_ne hn] using hv
  · simp only [evalF, Function.update_self, Function.update_of_ne hn, Function.update_of_ne hc]
  · obtain ⟨d, e⟩ := weight_term K LP hx (hE _ hc hc') (hE _ hn hn') (h.coefficient E hE) h.C_ne
      (h.exponent E hE) hv hw hR
    obtain ⟨d', e'⟩ := hMe E hE hx
    exact ⟨⟨d', d⟩, congrArg₂ (· * ·) e' e⟩
  · refine eF.trans (Eq.trans ?_ (congrArg (fun z => _ * (z * _))
      (congrArg₂ (· * ·) hp.2 eH).symm))
    have := h.C_ne
    simp only [Function.update_self]
    generalize P.pow (env c₀ * P.pow v (env n₀)) r = R at *
    generalize env c₀ * P.pow v (env n₀) = W at *
    field_simp

include LC in
/-- `y = ln (c x ^ n)`; `Ee` is `exp (r y)`. -/
theorem Weight.log {Ee : Expr} (hN : N ≠ x) (hc : c₀ ≠ x) (hn : n₀ ≠ x) (hc' : c₀ ≠ N)
    (hn' : n₀ ≠ N)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) →
      ∃ C r M, Weight I P env x N c₀ n₀ F F₁ Me Ce re C r M ∧
        ∀ y, DefinedF I P (Function.update env x y) Ee ∧
          evalF I P (Function.update env x y) Ee = I.exp (r * y))
    (hF₁ : ∀ A, DefinedF I P A F → DefinedF I P A F₁)
    (ho : (Expr.app1 .ln (powerArg x c₀ n₀)).occurs F₁ = true)
    (hA : ∀ A B : String → 𝕜, (∀ m, m ≠ x → B m = A m) →
      Agree I P A B (.app1 .ln (powerArg x c₀ n₀)) (.var x) → Agree I P A B F₁ H₁) :
    AntiderivSubstHoldsF I P x cs F
      (.app2 .mul (.app2 .mul Me (.pow (.app2 .mul Ce (.pow (powerArg x c₀ n₀) re)) (.int (-1))))
        (.var N))
      [(N, .app2 .mul Ee H₁)] [(N, .app1 .ln (powerArg x c₀ n₀))] := by
  refine antiderivSubstHoldsF_deriv hN fun env hcs => ?_
  obtain ⟨C, r, M, h, hEe⟩ := h env hcs
  refine ⟨fun w => M w * (C * P.pow (env c₀ * P.pow w (env n₀)) r)⁻¹,
    fun w => I.ln (env c₀ * P.pow w (env n₀)), fun v hF => ?_⟩
  obtain ⟨hv, hw⟩ := power_arg K hn hc ho (hF₁ _ hF)
  have hv0 := K.ne_zero _ _ hv
  have hd := LP.defined _ r hw
  have hW0 := K.ne_zero _ _ hd
  have hR := G.ne_zero _ _ hd
  obtain ⟨hM, hMe, eF⟩ := h.at_point v hv0 hF
  have hD : DefinedF I P (Function.update env x v) (powerArg x c₀ n₀) :=
    ⟨trivial, trivial, trivial, .inr (by
      simpa only [evalF, Function.update_self, Function.update_of_ne hn] using hv)⟩
  have eW : evalF I P (Function.update env x v) (powerArg x c₀ n₀) =
      env c₀ * P.pow v (env n₀) := by
    simp only [evalF, Function.update_self, Function.update_of_ne hn, Function.update_of_ne hc]
  obtain ⟨hH, eH⟩ := hA (Function.update env x v)
    (Function.update env x (I.ln (env c₀ * P.pow v (env n₀))))
    (fun m h => by rw [Function.update_of_ne h, Function.update_of_ne h])
    (fun _ => ⟨trivial, (Function.update_self ..).trans (congrArg I.ln eW).symm⟩) (hF₁ _ hF)
  obtain ⟨hE₁, hE₂⟩ := hEe (I.ln (env c₀ * P.pow v (env n₀)))
  have hl : HasStrictDerivAt I.ln (env c₀ * P.pow v (env n₀))⁻¹ (env c₀ * P.pow v (env n₀)) :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt ((LC.nhds _ hw).mono LC.ln)
      (continuousAt_inv₀ hW0)
  refine ⟨hasDerivAt_weight K LP G hv hw hM, ⟨⟨hD, eW ▸ hw⟩, congrArg I.ln eW⟩,
    fun E hE hx => ?_, ⟨hE₁, hH⟩, _, hl.comp v (hasStrictDerivAt_mul_pow K hv (env c₀)),
    mul_ne_zero (inv_ne_zero hW0) (mul_ne_zero (mul_ne_zero h.n_ne hW0) (inv_ne_zero hv0)), ?_⟩
  · obtain ⟨d, e⟩ := weight_term K LP hx (hE _ hc hc') (hE _ hn hn') (h.coefficient E hE) h.C_ne
      (h.exponent E hE) hv hw hR
    obtain ⟨d', e'⟩ := hMe E hE hx
    exact ⟨⟨d', d⟩, congrArg₂ (· * ·) e' e⟩
  · refine eF.trans (Eq.trans ?_ (congrArg (fun z => _ * (z * _))
      (congrArg₂ (· * ·) (hE₂.trans (LP.exp_ln _ _ hw).symm) eH).symm))
    have := h.C_ne
    beta_reduce
    generalize P.pow (env c₀ * P.pow v (env n₀)) r = R at *
    generalize env c₀ * P.pow v (env n₀) = W at *
    field_simp

omit LP G in
/-- The weight `x`, with `r = 1 / n`. -/
theorem Weight.one {env : String → 𝕜} (hc : env c₀ ≠ 0) (hn : env n₀ ≠ 0) (hn₁ : n₀ ≠ x)
    (hn₂ : n₀ ≠ N) :
    Weight I P env x N c₀ n₀ F₁ F₁ (.var x) (.var n₀) (.app2 .mul (.int 1) (inverseVar n₀))
      (env n₀) (env n₀)⁻¹ (fun w => w) where
  c_ne := hc
  n_ne := hn
  C_ne := hn
  coefficient E hE := ⟨trivial, hE _ hn₁ hn₂⟩
  exponent E hE := by
    have h := hE _ hn₁ hn₂
    obtain ⟨d, e⟩ := inv_term K (A := E) (e := .var n₀) trivial (show E n₀ ≠ 0 from h ▸ hn)
    exact ⟨⟨trivial, d⟩, (congrArg₂ (· * ·) Int.cast_one e).trans
      ((one_mul _).trans (congrArg _ h))⟩
  at_point v hv _ := by
    refine ⟨(hasDerivAt_id v).congr_deriv ?_, fun E _ hx => ⟨trivial, hx⟩, ?_⟩ <;> field_simp

omit LP G in
/-- The weight `(e x) ^ (m + 1)`, with `r = (m + 1) / n`. -/
theorem Weight.pow {env : String → 𝕜} (he : env e₀ ≠ 0) (hc : env c₀ ≠ 0) (hn : env n₀ ≠ 0)
    (he₁ : e₀ ≠ x) (he₂ : e₀ ≠ N) (hm₁ : m₀ ≠ x) (hm₂ : m₀ ≠ N) (hn₁ : n₀ ≠ x) (hn₂ : n₀ ≠ N) :
    Weight I P env x N c₀ n₀ (.app2 .mul (.pow (.app2 .mul (.var e₀) (.var x)) (.var m₀)) F₁) F₁
      (.pow (.app2 .mul (.var e₀) (.var x)) (.app2 .add (.var m₀) (.int 1)))
      (.app2 .mul (.var e₀) (.var n₀))
      (.app2 .mul (.app2 .add (.var m₀) (.int 1)) (inverseVar n₀))
      (env e₀ * env n₀) ((env m₀ + 1) * (env n₀)⁻¹)
      (fun w => P.pow (env e₀ * w) (env m₀ + 1)) where
  c_ne := hc
  n_ne := hn
  C_ne := mul_ne_zero he hn
  coefficient E hE := ⟨⟨trivial, trivial⟩, congrArg₂ (· * ·) (hE _ he₁ he₂) (hE _ hn₁ hn₂)⟩
  exponent E hE := by
    have h := hE _ hn₁ hn₂
    obtain ⟨d, e⟩ := inv_term K (A := E) (e := .var n₀) trivial (show E n₀ ≠ 0 from h ▸ hn)
    exact ⟨⟨⟨trivial, trivial⟩, d⟩, congrArg₂ (· * ·)
      (congrArg₂ (· + ·) (hE _ hm₁ hm₂) Int.cast_one) (e.trans (congrArg _ h))⟩
  at_point v hv0 hF := by
    have hev : P.powDefined (env e₀ * v) (env m₀) := by
      obtain ⟨⟨-, -, h | h⟩, -⟩ := hF
      · exact absurd h.1 (by simp [Expr.closed])
      · simpa only [evalF, Function.update_self, Function.update_of_ne he₁,
          Function.update_of_ne hm₁] using h
    have hev' := K.shift_defined _ _ 1 hev
    have hp1 := K.pow_add_int (env e₀ * v) (env m₀) 1 (mul_ne_zero he hv0)
    rw [Int.cast_one] at hev' hp1
    refine ⟨?_, fun E hE hx => ?_, ?_⟩
    · have := (K.deriv _ _ hev').comp v ((hasDerivAt_id v).const_mul (env e₀))
      refine this.congr_deriv ?_
      have h4 : P.pow (env e₀ * v) (env m₀ + 1 - 1) = P.pow (env e₀ * v) (env m₀) := by
        rw [add_sub_cancel_right]
      simp only [h4, hp1, zpow_one]
      field_simp
    · have e₃ : evalF I P E (.pow (.app2 .mul (.var e₀) (.var x)) (.app2 .add (.var m₀) (.int 1))) =
          P.pow (env e₀ * v) (env m₀ + 1) := by
        simp only [evalF, hE _ he₁ he₂, hE _ hm₁ hm₂, hx, Int.cast_one]
      refine ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, .inr ?_⟩, e₃⟩
      simpa only [evalF, hE _ he₁ he₂, hE _ hm₁ hm₂, hx, Int.cast_one] using hev'
    · have e₃ : evalF I P (Function.update env x v)
          (.pow (.app2 .mul (.var e₀) (.var x)) (.var m₀)) = P.pow (env e₀ * v) (env m₀) := by
        simp only [evalF, Function.update_self, Function.update_of_ne he₁,
          Function.update_of_ne hm₁]
      refine (congrArg (· * _) e₃).trans ?_
      simp only [hp1, zpow_one]
      field_simp

end OSR.FractionalPower
