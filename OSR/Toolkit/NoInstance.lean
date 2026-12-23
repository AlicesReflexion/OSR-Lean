module

public import OSR.HeadSemantics

/-!
Rules with no instance over ℝ.

`CRule.NoRealInstance hs r` says that no real values of the parameters satisfy the conditions of
`r` while its integrand is defined around a point, neither with integer powers (v1) nor under
`fractional_powers/1`.  Every real statement about such a rule is empty, so
`data/no-instance.tsv` lists it and the exporter takes no proof there.

Both readings of a power are special cases of `PowerExt.realWeak` (`CRule.noRealInstance_of`), so
one argument about `CondF` and `DefinedF` settles both.
-/

@[expose] public section

namespace OSR.Calculus

open OSR OSR.FractionalPower Filter Topology

/-- No instance of `r` over ℝ, for every meaning of its functions that gives the heads `hs`
(`[]` if it uses none) their registered meaning. -/
def CRule.NoRealInstance (hs : List HeadSem) (r : CRule) : Prop :=
  ∀ E : Ext ℝ, E.Admits HeadSem.real hs →
    (∀ env : String → ℝ, (∀ c ∈ r.conditions, c.Holds (Interp.real.withExt E) env) → ∀ t : ℝ,
      ¬ ∀ᶠ v in 𝓝 t, Defined (Interp.real.withExt E) (Function.update env r.x v) r.body) ∧
    ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, CondF (Interp.real.withExt E) (PowerExt.realWith E) env c) → ∀ t : ℝ,
        ¬ ∀ᶠ v in 𝓝 t,
          DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env r.x v) r.body

/-- The conditions of `r` contradict each other over ℂ, for every meaning of its functions that
gives the heads `hs` their registered meaning. -/
def CRule.NoComplexInstance (hs : List HeadSem) (r : CRule) : Prop :=
  ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
    (¬ ∀ c ∈ r.conditions, c.Holds (Interp.complex.withExt E) env) ∧
      ¬ ∀ c ∈ r.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c

/-- Real powers, defined where they are in v1 or under `fractional_powers/1`. -/
noncomputable def _root_.OSR.FractionalPower.PowerExt.realWeak (E : Ext ℝ) :
    PowerExt (Interp.real.withExt E) where
  pow u p := u ^ p
  powDefined u p := 0 < u ∨ ∃ k : ℤ, p = k ∧ (k < 0 → u ≠ 0)

@[simp] theorem realWeak_pow (E : Ext ℝ) (u p : ℝ) : (PowerExt.realWeak E).pow u p = u ^ p := rfl

@[simp] theorem realWeak_powDefined (E : Ext ℝ) (u p : ℝ) :
    (PowerExt.realWeak E).powDefined u p ↔ 0 < u ∨ ∃ k : ℤ, p = k ∧ (k < 0 → u ≠ 0) := Iff.rfl

section Transfer

variable (E : Ext ℝ) (env : String → ℝ)

theorem evalF_realWeak (e : Expr) :
    evalF (Interp.real.withExt E) (PowerExt.realWeak E) env e =
        evalF (Interp.real.withExt E) (PowerExt.realWith E) env e ∧
      evalArgsF (Interp.real.withExt E) (PowerExt.realWeak E) env e =
        evalArgsF (Interp.real.withExt E) (PowerExt.realWith E) env e := by
  induction e with
  | app1 op a ih => cases op <;> simp [evalF, evalArgsF, ih.1]
  | app2 op a b iha ihb => cases op <;> simp [evalF, evalArgsF, iha.1, ihb.1]
  | pow a e iha ihe =>
    refine ⟨?_, by simp [evalArgsF]⟩
    simp only [evalF, iha.1, ihe.1]
    rfl
  | const c => cases c; simp [evalF, evalArgsF]
  | _ => simp_all [evalF, evalArgsF]

theorem definedF_realWeak (e : Expr) :
    (DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env e →
        DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env e) ∧
      (DefinedArgsF (Interp.real.withExt E) (PowerExt.realWith E) env e →
        DefinedArgsF (Interp.real.withExt E) (PowerExt.realWeak E) env e) := by
  have hv := fun e => (evalF_realWeak E env e).1
  have ha := fun e => (evalF_realWeak E env e).2
  induction e with
  | app1 op a ih =>
    refine ⟨?_, by simp [DefinedArgsF]⟩
    cases op <;> simp only [DefinedF, hv] <;> tauto
  | app2 op a b iha ihb =>
    refine ⟨?_, by simp [DefinedArgsF]⟩
    cases op <;> simp only [DefinedF, hv] <;> tauto
  | pow a e iha ihe =>
    refine ⟨?_, by simp [DefinedArgsF]⟩
    simp only [DefinedF, hv]
    rintro ⟨h1, h2, h⟩
    refine ⟨iha.1 h1, ihe.1 h2, h.imp id fun h => ?_⟩
    rcases h with h | ⟨h, k, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, fun _ => h⟩
  | cons a r iha ihr =>
    refine ⟨by simp [DefinedF], ?_⟩
    simp only [DefinedArgsF]
    tauto
  | nil => simp [DefinedF, DefinedArgsF]
  | var _ => simp [DefinedF, DefinedArgsF]
  | int _ => simp [DefinedF, DefinedArgsF]
  | const _ => simp [DefinedF, DefinedArgsF]
  | head s a iha =>
    refine ⟨?_, by simp [DefinedArgsF]⟩
    simp only [DefinedF, ha]; tauto
  | fn f a iha =>
    refine ⟨?_, by simp [DefinedArgsF]⟩
    simp only [DefinedF, ha]; tauto
  | bind s x b a ihb iha =>
    refine ⟨?_, by simp [DefinedArgsF]⟩
    simp only [DefinedF, ha]; tauto

theorem evalF_realWeak_eq_eval (e : Expr) :
    (Defined (Interp.real.withExt E) env e →
        evalF (Interp.real.withExt E) (PowerExt.realWeak E) env e =
          eval (Interp.real.withExt E) env e) ∧
      (DefinedArgs (Interp.real.withExt E) env e →
        evalArgsF (Interp.real.withExt E) (PowerExt.realWeak E) env e =
          evalArgs (Interp.real.withExt E) env e) :=
  evalF_eq_eval_and _ _ (fun u k => Real.rpow_intCast u k) env e

theorem definedF_realWeak_of_defined (e : Expr) :
    (Defined (Interp.real.withExt E) env e →
        DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env e) ∧
      (DefinedArgs (Interp.real.withExt E) env e →
        DefinedArgsF (Interp.real.withExt E) (PowerExt.realWeak E) env e) := by
  have hv := fun e => (evalF_realWeak_eq_eval E env e).1
  have ha := fun e => (evalF_realWeak_eq_eval E env e).2
  induction e with
  | app1 op a ih =>
    refine ⟨?_, by simp [DefinedArgs]⟩
    cases op <;> simp only [DefinedF, Defined] <;> intro h <;>
      first | exact ih.1 h | exact ⟨ih.1 h.1, by rw [hv a h.1]; exact h.2⟩
  | app2 op a b iha ihb =>
    refine ⟨?_, by simp [DefinedArgs]⟩
    cases op <;> simp only [DefinedF, Defined] <;> intro h <;>
      first
        | exact ⟨iha.1 h.1, ihb.1 h.2⟩
        | exact ⟨iha.1 h.1, ihb.1 h.2.1, by rw [hv b h.2.1]; exact h.2.2⟩
        | exact ⟨iha.1 h.1, ihb.1 h.2.1, by rw [hv a h.1, hv b h.2.1]; exact h.2.2⟩
  | pow a e iha ihe =>
    refine ⟨?_, by simp [DefinedArgs]⟩
    simp only [DefinedF, Defined]
    rintro ⟨h1, h2, n, hn, h⟩
    refine ⟨iha.1 h1, ihe.1 h2, Or.inr (Or.inr ⟨n, ?_, ?_⟩)⟩
    · rw [hv e h2]; exact (Interp.toInt?_eq _ _ _).1 hn
    · rw [hv a h1]; exact h
  | cons a r iha ihr =>
    refine ⟨by simp [Defined], ?_⟩
    simp only [DefinedArgsF, DefinedArgs]
    tauto
  | nil => simp [Defined, DefinedArgsF]
  | var _ => simp [DefinedF, DefinedArgs]
  | int _ => simp [DefinedF, DefinedArgs]
  | const _ => simp [DefinedF, DefinedArgs]
  | head s a iha =>
    refine ⟨?_, by simp [DefinedArgs]⟩
    simp only [DefinedF, Defined]
    exact fun h => ⟨iha.2 h.1, by rw [ha a h.1]; exact h.2⟩
  | fn f a iha =>
    refine ⟨?_, by simp [DefinedArgs]⟩
    simp only [DefinedF, Defined]
    exact fun h => ⟨iha.2 h.1, by rw [ha a h.1]; exact h.2⟩
  | bind s x b a ihb iha =>
    refine ⟨?_, by simp [DefinedArgs]⟩
    simp only [DefinedF, Defined]
    exact fun h => ⟨iha.2 h.1, h.2.1, by rw [ha a h.1]; exact h.2.2⟩

theorem condF_realWeak (c : Cond) :
    CondF (Interp.real.withExt E) (PowerExt.realWith E) env c →
      CondF (Interp.real.withExt E) (PowerExt.realWeak E) env c := by
  have hv := fun e => (evalF_realWeak E env e).1
  have ha := fun e => (evalF_realWeak E env e).2
  have hd := fun e => (definedF_realWeak E env e).1
  have hda := fun e => (definedF_realWeak E env e).2
  induction c with
  | or c d ihc ihd => exact Or.imp ihc ihd
  | pred s x b a =>
    simp only [CondF, ha]; exact fun h => ⟨hda _ h.1, h.2⟩
  | _ =>
    simp only [CondF, hv]
    first
      | exact fun h => ⟨hd _ h.1, hd _ h.2.1, h.2.2⟩
      | exact fun h => ⟨hd _ h.1, h.2⟩
      | exact hd _

theorem condF_realWeak_of_holds (c : Cond) :
    c.Holds (Interp.real.withExt E) env →
      CondF (Interp.real.withExt E) (PowerExt.realWeak E) env c := by
  have hv := fun e => (evalF_realWeak_eq_eval E env e).1
  have ha := fun e => (evalF_realWeak_eq_eval E env e).2
  have hd := fun e => (definedF_realWeak_of_defined E env e).1
  have hda := fun e => (definedF_realWeak_of_defined E env e).2
  induction c with
  | or c d ihc ihd => exact Or.imp ihc ihd
  | pred s x b a =>
    simp only [CondF, Cond.Holds]
    exact fun h => ⟨hda _ h.1, h.2.1, by rw [ha _ h.1]; exact h.2.2⟩
  | _ =>
    simp only [CondF, Cond.Holds]
    first
      | exact fun h => ⟨hd _ h.1, hd _ h.2.1, by rw [hv _ h.1, hv _ h.2.1]; exact h.2.2⟩
      | exact fun h => ⟨hd _ h.1, by rw [hv _ h.1]; exact h.2⟩
      | exact hd _

end Transfer

/-- One argument for both readings of a power. -/
theorem CRule.noRealInstance_of {hs : List HeadSem} {r : CRule}
    (h : ∀ E : Ext ℝ, E.Admits HeadSem.real hs → ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, CondF (Interp.real.withExt E) (PowerExt.realWeak E) env c) →
      ∀ t : ℝ, (∀ᶠ v in 𝓝 t, DefinedF (Interp.real.withExt E) (PowerExt.realWeak E)
        (Function.update env r.x v) r.body) → False) :
    r.NoRealInstance hs :=
  fun E hE =>
    ⟨fun env hc t ht => h E hE env (fun c hm => condF_realWeak_of_holds E env c (hc c hm)) t
        (ht.mono fun _ hv => (definedF_realWeak_of_defined E _ _).1 hv),
      fun env hc t ht => h E hE env (fun c hm => condF_realWeak E env c (hc c hm)) t
        (ht.mono fun _ hv => (definedF_realWeak E _ _).1 hv)⟩

/-- The conditions and the integrand at one point already contradict each other. -/
theorem CRule.noRealInstance_at {hs : List HeadSem} {r : CRule}
    (h : ∀ E : Ext ℝ, ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, CondF (Interp.real.withExt E) (PowerExt.realWeak E) env c) →
      ∀ t : ℝ, DefinedF (Interp.real.withExt E) (PowerExt.realWeak E)
        (Function.update env r.x t) r.body → False) :
    r.NoRealInstance hs :=
  noRealInstance_of fun E _ env hc t ht => h E env hc t ht.self_of_nhds

/-! ### Conditions that contradict each other -/

section Powers

variable (E : Ext ℝ) (env : String → ℝ) (a : Expr)

@[simp ↓] theorem evalF_ofNat (n : ℕ) :
    evalF (Interp.real.withExt E) (PowerExt.realWeak E) env (.pow a (.int n)) =
      evalF (Interp.real.withExt E) (PowerExt.realWeak E) env a ^ n := by
  simp only [evalF, realWeak_pow, Int.cast_natCast]
  exact Real.rpow_natCast _ _

@[simp ↓] theorem evalF_two :
    evalF (Interp.real.withExt E) (PowerExt.realWeak E) env (.pow a (.int 2)) =
      evalF (Interp.real.withExt E) (PowerExt.realWeak E) env a ^ 2 := evalF_ofNat E env a 2

@[simp ↓] theorem evalF_four :
    evalF (Interp.real.withExt E) (PowerExt.realWeak E) env (.pow a (.int 4)) =
      evalF (Interp.real.withExt E) (PowerExt.realWeak E) env a ^ 4 := evalF_ofNat E env a 4

@[simp ↓] theorem evalF_neg_one :
    evalF (Interp.real.withExt E) (PowerExt.realWeak E) env (.pow a (.int (-1))) =
      (evalF (Interp.real.withExt E) (PowerExt.realWeak E) env a)⁻¹ := by
  simp only [evalF, realWeak_pow, Int.cast_neg, Int.cast_one]
  exact Real.rpow_neg_one _

theorem definedF_ofNat (n : ℕ) :
    DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env (.pow a (.int n)) ↔
      DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env a := by
  simp only [DefinedF, evalF, realWeak_powDefined, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inr (Or.inr ⟨n, by simp, fun h => by omega⟩)⟩⟩

@[simp ↓] theorem definedF_two :
    DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env (.pow a (.int 2)) ↔
      DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env a := definedF_ofNat E env a 2

@[simp ↓] theorem definedF_four :
    DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env (.pow a (.int 4)) ↔
      DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env a := definedF_ofNat E env a 4

@[simp ↓] theorem definedF_neg_one :
    DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env (.pow a (.int (-1))) ↔
      DefinedF (Interp.real.withExt E) (PowerExt.realWeak E) env a ∧
        evalF (Interp.real.withExt E) (PowerExt.realWeak E) env a ≠ 0 := by
  simp only [DefinedF, realWeak_powDefined, true_and]
  constructor
  · rintro ⟨h, ⟨-, n, hn, h0⟩ | h0 | ⟨k, hk, h0⟩⟩
    · have := (Interp.toInt?_eq _ _ _).1 hn
      simp only [evalF] at this
      exact ⟨h, h0 (by exact_mod_cast (show (n : ℝ) < 0 by rw [← this]; norm_num))⟩
    · exact ⟨h, h0.ne'⟩
    · simp only [evalF] at hk
      exact ⟨h, h0 (by exact_mod_cast (show (k : ℝ) < 0 by rw [← hk]; norm_num))⟩
  · exact fun h => ⟨h.1, Or.inr (Or.inr ⟨-1, by simp [evalF], fun _ => h.2⟩)⟩

end Powers

/-! ### Signs of a quadratic -/

section Signs

variable {a b c d e x : ℝ}

/-- `d (1 - c² x²) ≤ 0` inside the interval if `d ≤ 0`. -/
theorem nonpos_of_inside (h : e = -(c ^ 2 * d)) (hd : d ≤ 0) (hx : (c * x) ^ 2 ≤ 1) :
    d + e * x ^ 2 ≤ 0 := by
  subst h; nlinarith [mul_nonneg (neg_nonneg.2 hd) (sub_nonneg.2 hx)]

/-- `d (1 - c² x²) ≤ 0` outside the interval if `d ≥ 0`. -/
theorem nonpos_of_outside (h : e = -(c ^ 2 * d)) (hd : 0 ≤ d) (hx : 1 ≤ (c * x) ^ 2) :
    d + e * x ^ 2 ≤ 0 := by
  subst h; nlinarith [mul_nonneg hd (sub_nonneg.2 hx)]

/-- `d (1 + c² x²) ≤ 0` if `d ≤ 0`. -/
theorem nonpos_of_sum (h : e = c ^ 2 * d) (hd : d ≤ 0) : d + e * x ^ 2 ≤ 0 := by
  subst h; nlinarith [mul_nonneg (neg_nonneg.2 hd) (sq_nonneg (c * x))]

theorem one_le_sq_of_inv (h0 : x ≠ 0) (h1 : -1 ≤ x⁻¹) (h2 : x⁻¹ ≤ 1) : 1 ≤ x ^ 2 := by
  have h : x⁻¹ ^ 2 ≤ 1 := by nlinarith
  rw [inv_pow] at h
  have h3 : 0 < x ^ 2 := by positivity
  rcases inv_le_one_iff₀.1 h with h | h <;> linarith

/-- An exponent `n + 1/2` is not an integer. -/
theorem not_int_of_half {p s : ℝ} {n : ℤ} (h : p + s = n) (hs : 2 * s = 1 ∨ 2 * s = -1) (k : ℤ) :
    p ≠ k := by
  rintro rfl
  have h2 : (2 * s : ℝ) = 2 * n - 2 * k := by linear_combination 2 * h
  rcases hs with hs | hs <;> rw [hs] at h2
  · have : (1 : ℤ) = 2 * n - 2 * k := by exact_mod_cast h2
    omega
  · have : (-1 : ℤ) = 2 * n - 2 * k := by exact_mod_cast h2
    omega

end Signs

/-- `a² + b² = 0`, as a condition. -/
abbrev sumSq (a b : String) : Cond :=
  .eq (.app2 .add (.pow (.var a) (.int 2)) (.pow (.var b) (.int 2))) (.int 0)

section

variable {E : Ext ℝ} {env : String → ℝ}

theorem sumSq_iff {a b : String} :
    CondF (Interp.real.withExt E) (PowerExt.realWeak E) env (sumSq a b) ↔
      env a = 0 ∧ env b = 0 := by
  have key : env a ^ 2 + env b ^ 2 = 0 ↔ env a = 0 ∧ env b = 0 :=
    ⟨fun h => ⟨by nlinarith [sq_nonneg (env a), sq_nonneg (env b)],
      by nlinarith [sq_nonneg (env a), sq_nonneg (env b)]⟩, by rintro ⟨h1, h2⟩; simp [h1, h2]⟩
  rw [← key]
  simp [CondF, DefinedF, evalF]

theorem ne_zero_iff {a : String} :
    CondF (Interp.real.withExt E) (PowerExt.realWeak E) env (.ne (.var a) (.int 0)) ↔
      env a ≠ 0 := by
  simp [CondF, DefinedF, evalF]

end

/-- `a² + b² = 0` with `a ≠ 0`. -/
theorem CRule.noRealInstance_sumSq_left {hs : List HeadSem} {r : CRule} (a b : String)
    (h : sumSq a b ∈ r.conditions) (h' : .ne (.var a) (.int 0) ∈ r.conditions) :
    r.NoRealInstance hs :=
  noRealInstance_of fun _ _ _ hc _ _ => ne_zero_iff.1 (hc _ h') (sumSq_iff.1 (hc _ h)).1

/-- `a² + b² = 0` with `b ≠ 0`. -/
theorem CRule.noRealInstance_sumSq_right {hs : List HeadSem} {r : CRule} (a b : String)
    (h : sumSq a b ∈ r.conditions) (h' : .ne (.var b) (.int 0) ∈ r.conditions) :
    r.NoRealInstance hs :=
  noRealInstance_of fun _ _ _ hc _ _ => ne_zero_iff.1 (hc _ h') (sumSq_iff.1 (hc _ h)).2

/-- `a² + b² = 0` with `b c - a d ≠ 0`. -/
theorem CRule.noRealInstance_sumSq_det {hs : List HeadSem} {r : CRule} (a b c d : String)
    (h : sumSq a b ∈ r.conditions)
    (h' : .ne (.app2 .add (.app2 .mul (.var b) (.var c))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.var d))) (.int 0) ∈ r.conditions) :
    r.NoRealInstance hs :=
  noRealInstance_of fun _ _ env hc _ _ => by
    have h1 := sumSq_iff.1 (hc _ h)
    have h2 := hc _ h'
    simp [CondF, DefinedF, evalF, h1] at h2

end OSR.Calculus
