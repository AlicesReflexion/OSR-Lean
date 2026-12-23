module

public import OSR.Toolkit.RealTrigRule

@[expose] public section

/-!
# Rules with a free factor `ff[e, f]`, over ℝ

RUBI's `FreeFactors[Tan[e + f x], x]` is stated as an arbitrary value `ff[e, f]`. Such a rule
holds for every open part if the rule with a variable `z` in place of `ff[e, f]` holds over ℝ.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `z` in place of every function metavariable. -/
def abstractFn (z : String) : Expr → Expr
  | .app1 o a => .app1 o (abstractFn z a)
  | .app2 o a b => .app2 o (abstractFn z a) (abstractFn z b)
  | .pow a b => .pow (abstractFn z a) (abstractFn z b)
  | .fn _ _ => .var z
  | e => e

/-- `abstractFn` for a condition. -/
def abstractCond (z : String) : Cond → Cond
  | .ne a b => .ne (abstractFn z a) (abstractFn z b)
  | .gt a b => .gt (abstractFn z a) (abstractFn z b)
  | .eq a b => .eq (abstractFn z a) (abstractFn z b)
  | .ge a b => .ge (abstractFn z a) (abstractFn z b)
  | .int a => .int (abstractFn z a)
  | .nint a => .nint (abstractFn z a)
  | .rat a => .rat (abstractFn z a)
  | .nrat a => .nrat (abstractFn z a)
  | .defined a => .defined (abstractFn z a)
  | .or c d => .or (abstractCond z c) (abstractCond z d)
  | c => c

/-- `u` is the only function metavariable in `e`, and `z` does not occur. -/
def Abstractable (u : Expr) (z : String) : Expr → Prop
  | .var n => n ≠ z
  | .int _ | .const _ => True
  | .app1 _ a => Abstractable u z a
  | .app2 _ a b => Abstractable u z a ∧ Abstractable u z b
  | .pow a b => Abstractable u z a ∧ Abstractable u z b
  | .fn g as => Expr.fn g as = u
  | _ => False

/-- `Abstractable` for a condition. -/
def AbstractableCond (u : Expr) (z : String) : Cond → Prop
  | .ne a b | .gt a b | .eq a b | .ge a b => Abstractable u z a ∧ Abstractable u z b
  | .int a | .nint a | .rat a | .nrat a | .defined a => Abstractable u z a
  | .or c d => AbstractableCond u z c ∧ AbstractableCond u z d
  | .pred _ _ _ _ => False

variable {E : Ext ℝ} {u : Expr} {z : String}

/-- `B` has the value of `u` in `A` for `z`, and the values of `A` for the other variables. -/
structure Abstracts (E : Ext ℝ) (u : Expr) (z : String) (A B : String → ℝ) : Prop where
  value : B z = evalF (Interp.real.withExt E) (PowerExt.realWith E) A u
  defined : DefinedF (Interp.real.withExt E) (PowerExt.realWith E) A u
  other : ∀ m, m ≠ z → B m = A m

variable {A B : String → ℝ}

theorem Abstracts.eval (S : Abstracts E u z A B) : ∀ {e : Expr}, Abstractable u z e →
    evalF (Interp.real.withExt E) (PowerExt.realWith E) A e =
      evalF Interp.real PowerExt.real B (abstractFn z e)
  | .var _, h => (S.other _ h).symm
  | .int _, _ | .const .pi, _ => rfl
  | .fn g as, h => by
    have h : Expr.fn g as = u := h
    exact (S.value.trans (congrArg _ h.symm)).symm
  | .app1 o a, h => by
    have := S.eval (e := a) h
    cases o <;> simp only [abstractFn, evalF, this] <;> rfl
  | .app2 o a b, h => by
    have h₁ := S.eval h.1
    have h₂ := S.eval h.2
    cases o <;> simp only [abstractFn, evalF, h₁, h₂] <;> rfl
  | .pow a b, h => by
    have h₁ := S.eval h.1
    have h₂ := S.eval h.2
    simp only [abstractFn, evalF, h₁, h₂]
    rfl

theorem closed_abstractFn : ∀ {e : Expr}, (abstractFn z e).closed = e.closed
  | .var _ | .int _ | .const _ | .fn _ _ | .nil | .cons _ _ | .head _ _ | .bind _ _ _ _ => rfl
  | .app1 _ a => closed_abstractFn (e := a)
  | .app2 _ a b => by simp only [abstractFn, Expr.closed, closed_abstractFn]
  | .pow a b => by simp only [abstractFn, Expr.closed, closed_abstractFn]

theorem Abstracts.definedF (S : Abstracts E u z A B) : ∀ {e : Expr}, Abstractable u z e →
    (DefinedF (Interp.real.withExt E) (PowerExt.realWith E) A e ↔
      DefinedF Interp.real PowerExt.real B (abstractFn z e))
  | .var _, _ | .int _, _ | .const _, _ => Iff.rfl
  | .fn g as, h => by
    have h : Expr.fn g as = u := h
    exact iff_of_true (h.symm ▸ S.defined) trivial
  | .app1 o a, h => by
    have h₁ := S.definedF (e := a) h
    have h₂ := S.eval (e := a) h
    cases o <;> simp only [abstractFn, DefinedF, h₁, h₂] <;> rfl
  | .app2 o a b, h => by
    have h₁ := S.definedF h.1
    have h₂ := S.definedF h.2
    have h₃ := S.eval h.1
    have h₄ := S.eval h.2
    cases o <;> simp only [abstractFn, DefinedF, h₁, h₂, h₃, h₄] <;> rfl
  | .pow a b, h => by
    have h₁ := S.definedF h.1
    have h₂ := S.definedF h.2
    have h₃ := S.eval h.1
    have h₄ := S.eval h.2
    simp only [abstractFn, DefinedF, h₁, h₂, h₃, h₄, closed_abstractFn]
    rfl

theorem Abstracts.condF (S : Abstracts E u z A B) : ∀ {c : Cond}, AbstractableCond u z c →
    CondF (Interp.real.withExt E) (PowerExt.realWith E) A c →
      CondF Interp.real PowerExt.real B (abstractCond z c)
  | .or c d, h, h' => h'.imp (S.condF h.1) (S.condF h.2)
  | .ne a b, h, h' | .gt a b, h, h' | .eq a b, h, h' | .ge a b, h, h' => by
    simp only [CondF, S.definedF h.1, S.definedF h.2, S.eval h.1, S.eval h.2] at h'
    exact h'
  | .int a, h, h' | .nint a, h, h' | .rat a, h, h' | .nrat a, h, h' | .defined a, h, h' => by
    simp only [CondF, S.definedF (e := a) h, S.eval (e := a) h] at h'
    exact h'

variable {x N : String} {cs : List Cond} {F H g κe e : Expr}

variable (E u z) in
/-- The value of `u` depends only on variables other than `x` and `N`. -/
def FixedValue (x N : String) : Prop :=
  z ≠ x ∧ z ≠ N ∧ ∀ A A' : String → ℝ, (∀ m, m ≠ x → m ≠ N → A' m = A m) →
    evalF (Interp.real.withExt E) (PowerExt.realWith E) A' u =
      evalF (Interp.real.withExt E) (PowerExt.realWith E) A u ∧
    (DefinedF (Interp.real.withExt E) (PowerExt.realWith E) A u →
      DefinedF (Interp.real.withExt E) (PowerExt.realWith E) A' u)

theorem FixedValue.args {f a b : String} (ha : a ≠ x) (ha' : a ≠ N) (hb : b ≠ x) (hb' : b ≠ N)
    (hz : z ≠ x) (hz' : z ≠ N) :
    FixedValue E (.fn f (.cons (.var a) (.cons (.var b) .nil))) z x N := by
  refine ⟨hz, hz', fun A A' h => ?_⟩
  have h₁ := h a ha ha'
  have h₂ := h b hb hb'
  constructor
  · simp only [evalF, evalArgsF, h₁, h₂]
  · simp only [DefinedF, DefinedArgsF, evalF, evalArgsF, h₁, h₂, imp_self]

variable (E u z) in
/-- The assignment for the rule with `z`. -/
noncomputable def abstractEnv (env : String → ℝ) : String → ℝ :=
  Function.update env z (evalF (Interp.real.withExt E) (PowerExt.realWith E) env u)

theorem Abstracts.env {env : String → ℝ}
    (hd : DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env u) :
    Abstracts E u z env (abstractEnv E u z env) :=
  ⟨Function.update_self .., hd, fun _ h => Function.update_of_ne h ..⟩

theorem Abstracts.update {env : String → ℝ} (hu : FixedValue E u z x N)
    (hd : DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env u) (v : ℝ) :
    Abstracts E u z (Function.update env x v) (Function.update (abstractEnv E u z env) x v) := by
  obtain ⟨h₁, h₂⟩ := hu.2.2 env (Function.update env x v) fun m h _ => Function.update_of_ne h ..
  refine ⟨?_, h₂ hd, fun m h => ?_⟩
  · rw [Function.update_of_ne hu.1, h₁]
    exact Function.update_self ..
  · by_cases hm : m = x
    · rw [hm, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hm, Function.update_of_ne hm]
      exact Function.update_of_ne h ..

/-- A substitution rule with a free factor `u` holds over ℝ with every open part if the rule with
the variable `z` in place of `u` holds over ℝ. -/
theorem antiderivSubstHoldsF_abstract (hN : N ≠ x) (hu : FixedValue E u z x N)
    (hd : Cond.ne u (.int 0) ∈ cs) (hc : ∀ c ∈ cs, AbstractableCond u z c)
    (hF : Abstractable u z F) (hH : Abstractable u z H) (hg : Abstractable u z g)
    (hκ : Abstractable u z κe)
    (h : AntiderivSubstHoldsF Interp.real PowerExt.real x (cs.map (abstractCond z))
      (abstractFn z F) (.app2 .mul (abstractFn z κe) (.var N)) [(N, abstractFn z H)]
      [(N, abstractFn z g)]) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) x cs F
      (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF'
  have hd := (hcs _ hd).1
  have S := Abstracts.update hu hd
  have hs : ∀ v, substAtF (Interp.real.withExt E) (PowerExt.realWith E) env [(N, g)] x N v =
      substAtF Interp.real PowerExt.real (abstractEnv E u z env) [(N, abstractFn z g)] x N v :=
    fun v => by
      simp only [substAtF, List.lookup, beq_self_eq_true]
      exact (S v).eval hg
  have S₂ : ∀ Φ v, Abstracts E u z
      (substEnvF (Interp.real.withExt E) (PowerExt.realWith E) env [N] [(N, g)] Φ x v)
      (substEnvF Interp.real PowerExt.real (abstractEnv E u z env) [N] [(N, abstractFn z g)] Φ x
        v) := fun Φ v => by
    obtain ⟨h₁, h₂⟩ := hu.2.2 env
      (substEnvF (Interp.real.withExt E) (PowerExt.realWith E) env [N] [(N, g)] Φ x v)
      fun m h h' => by
        rw [substEnvF, Function.update_of_ne h, ite_eq_right (by simpa using h')]
    refine ⟨?_, h₂ hd, fun m h => ?_⟩
    · rw [substEnvF, Function.update_of_ne hu.1, ite_eq_right (by simpa using hu.2.1), h₁]
      exact Function.update_self ..
    · by_cases hm : m = x
      · rw [hm, substEnvF, substEnvF, Function.update_self, Function.update_self]
      rw [substEnvF, substEnvF, Function.update_of_ne hm, Function.update_of_ne hm]
      by_cases hm' : m = N
      · rw [hm', ite_eq_left (List.mem_singleton_self N), ite_eq_left (List.mem_singleton_self N), hs]
      · rw [ite_eq_right (by simpa using hm'), ite_eq_right (by simpa using hm')]
        exact Function.update_of_ne h ..
  have hG : Abstractable u z (.app2 .mul κe (.var N)) := ⟨hκ, hu.2.1.symm⟩
  obtain ⟨h₁, h₂⟩ := h (abstractEnv E u z env) (fun c hc' => by
      obtain ⟨c, h, rfl⟩ := List.mem_map.1 hc'
      exact (Abstracts.env hd).condF (hc c h) (hcs c h)) t
    (hF'.mono fun v => ((S v).definedF hF).1)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hi
    obtain ⟨h₃, h₄⟩ := h₁ _ (List.mem_singleton_self _)
    refine ⟨h₃.mono fun v hv g' hg' => ?_, ?_⟩
    · obtain rfl : g = g' := by simpa using hg'
      exact ((S v).definedF hg).2 (hv _ (by simp))
    · rw [hs]
      exact h₄.mono fun v => ((S v).definedF hH).2
  · obtain ⟨h₃, h₄⟩ := h₂ Φ fun i hi => by
      obtain rfl := List.mem_singleton.1 hi
      have := hΦ _ (List.mem_singleton_self _)
      rwa [hs, (S _).eval hH] at this
    constructor
    · filter_upwards [h₃] with v hv
      exact ((S₂ Φ v).definedF hG).2 hv
    · rw [(S t).eval hF]
      exact h₄.congr_of_eventuallyEq (.of_forall fun v => (S₂ Φ v).eval hG)

/-- The same for a rule that leaves out the zeros of `e`. -/
theorem away_abstract (hN : N ≠ x) (hu : FixedValue E u z x N)
    (hd : Cond.ne u (.int 0) ∈ cs) (hc : ∀ c ∈ cs, AbstractableCond u z c)
    (hF : Abstractable u z F) (hH : Abstractable u z H) (hg : Abstractable u z g)
    (hκ : Abstractable u z κe) (he : Abstractable u z e)
    (h : ExcludedIsolatedF Interp.real PowerExt.real x (cs.map (abstractCond z)) (abstractFn z F)
        [abstractFn z e] ∧
      AntiderivSubstHoldsF Interp.real PowerExt.real x (cs.map (abstractCond z))
        (away (abstractFn z F) [abstractFn z e]) (.app2 .mul (abstractFn z κe) (.var N))
        [(N, abstractFn z H)] [(N, abstractFn z g)]) :
    ExcludedIsolatedF (Interp.real.withExt E) (PowerExt.realWith E) x cs F [e] ∧
      AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) x cs (away F [e])
        (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  refine ⟨fun env hcs t hF' e' he' => ?_, antiderivSubstHoldsF_abstract hN hu hd hc
    ⟨hF, trivial, he⟩ hH hg hκ h.2⟩
  obtain rfl := List.mem_singleton.1 he'
  have hd := (hcs _ hd).1
  have S := Abstracts.update hu hd
  refine (h.1 (abstractEnv E u z env) (fun c hc' => ?_) t
    (hF'.mono fun v => ((S v).definedF hF).1) _ (List.mem_singleton_self _)).mono fun v hv => ?_
  · obtain ⟨c, h, rfl⟩ := List.mem_map.1 hc'
    exact (Abstracts.env hd).condF (hc c h) (hcs c h)
  · rw [(S v).definedF he, (S v).eval he]
    exact hv

/-! ### Values -/

namespace RealRule

variable {a b c m p s t u w σ : ℝ}

theorem int_of_half (h : ∃ k : ℤ, m * 2⁻¹ = k) : ∃ k : ℤ, m = k :=
  h.imp' (2 * ·) fun k h => by
    push_cast
    linarith

theorem div_int (hm : ∃ k : ℤ, m = k) : (u * t⁻¹) ^ m = u ^ m * (t ^ m)⁻¹ := by
  obtain ⟨k, rfl⟩ := hm
  simp only [Real.rpow_intCast, mul_zpow, inv_zpow]

theorem sq_rpow (h : 0 ≤ w) : (w ^ 2) ^ p = w ^ (2 * p) := by
  rw [Real.rpow_mul h, Real.rpow_two]

theorem sq_rpow_sub (h : 0 < w) : (w ^ 2) ^ ((m + -1) * 2⁻¹) = w ^ m * w⁻¹ := by
  rw [sq_rpow h.le, show 2 * ((m + -1) * 2⁻¹) = m + -1 by ring, Real.rpow_add h,
    Real.rpow_neg_one]

theorem sq_rpow_add (h : 0 < w) : (w ^ 2) ^ ((m + 1) * 2⁻¹) = w ^ m * w := by
  rw [sq_rpow h.le, show 2 * ((m + 1) * 2⁻¹) = m + 1 by ring, Real.rpow_add h, Real.rpow_one]

theorem inv_abs_rpow (c m : ℝ) : |c⁻¹| ^ m = ((c ^ 2)⁻¹) ^ (m * 2⁻¹) := by
  rw [← inv_pow, ← sq_abs, sq_rpow (abs_nonneg _), show 2 * (m * 2⁻¹) = m by ring]

theorem inv_rpow_even (h : ∃ k : ℤ, m * 2⁻¹ = k) :
    c⁻¹ ^ m = ((c ^ 2)⁻¹) ^ (m * 2⁻¹) := by
  rw [rpow_even h, inv_abs_rpow]

/-- `(d / c) ^ m = (d σ) ^ m (1 / c ^ 2) ^ (m / 2)`. -/
theorem mul_inv_rpow {d : ℝ} (hd : d ≠ 0) (hc : c ≠ 0) (hσ : c = σ * |c|) (hσ₂ : σ ^ 2 = 1)
    (hσ₀ : σ ≠ 0) (h : 0 < d * c⁻¹ ∨ d * c⁻¹ ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (d * c⁻¹) ^ m = (d * σ) ^ m * ((c ^ 2)⁻¹) ^ (m * 2⁻¹) := by
  have hc' : c⁻¹ = σ * |c⁻¹| := by
    have := abs_ne_zero.2 hc
    rw [abs_inv]
    nth_rw 1 [hσ]
    field_simp
    exact hσ₂.symm
  rw [(signed hd (inv_ne_zero hc) hc' hσ₀ h).1, inv_abs_rpow]

/-- `a + (a + b) tan²`. -/
theorem tan_sum (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) (a b : ℝ) :
    a + (a + b) * (s * c⁻¹) ^ 2 = (a + b * s ^ 2) * (c ^ 2)⁻¹ := by
  field_simp
  linear_combination a * h

theorem tan_sum₄ (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) (a b : ℝ) :
    a + 2 * a * (s * c⁻¹) ^ 2 + (a + b) * (s * c⁻¹) ^ 4 = (a + b * s ^ 4) * (c ^ 2)⁻¹ ^ 2 := by
  field_simp
  linear_combination a * (s ^ 2 + c ^ 2 + 1) * h

theorem tan_sum_sq (hc : c ≠ 0) (a b : ℝ) :
    a * (c ^ 2)⁻¹ ^ 2 + b * (s * c⁻¹) ^ 4 = (a + b * s ^ 4) * (c ^ 2)⁻¹ ^ 2 := by
  field_simp

end RealRule

end OSR.FractionalPower
