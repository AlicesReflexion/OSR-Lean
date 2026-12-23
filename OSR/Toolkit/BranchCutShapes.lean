module

public import OSR.Toolkit.BranchCutPoints
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Expressions that vary, by a check on their shape

`Moves cs x e` checks that `e` is made from `x` with sums, products, and powers in which every other
part is free of `x`, every factor and every exponent is not zero by the conditions `cs`. Such an
expression varies near every point near which it is defined, so its branch cut is a thin set
(`cutThin_of_moves`). It also accepts `(a + b x)/(c + d x)` and `k (a + b x)^p (c + d x)^q` where
the
conditions say `b c - a d ≠ 0`. `by decide` proves the check for the arguments of most logarithms
and
arctangents, such as `c (d + e x)^n`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `x` does not occur. -/
def FreeOf (x : String) : Expr → Bool
  | .var y => decide (y ≠ x)
  | .int _ => true
  | .app2 _ a b | .pow a b => FreeOf x a && FreeOf x b
  | _ => false

/-- `n` is a factor. -/
def HasFactor (n : String) : Expr → Bool
  | .var m => decide (m = n)
  | .app2 .mul a b => HasFactor n a || HasFactor n b
  | _ => false

/-- The condition `n ≠ 0`, or that a product with the factor `n` is not zero. -/
def Cond.saysNonzero (n : String) : Cond → Bool
  | .ne e (.int 0) => HasFactor n e
  | _ => false

/-- Not zero by the conditions. -/
def Nonzero (cs : List Cond) : Expr → Bool
  | .var n => cs.any (Cond.saysNonzero n)
  | .int k => decide (k ≠ 0)
  | .app2 .mul a b => Nonzero cs a && Nonzero cs b
  | _ => false

/-- The coefficients of `a + b x`. -/
def Linear (x : String) : Expr → Option (String × String)
  | .app2 .add (.var a) (.app2 .mul (.var b) (.var y)) =>
    if a ≠ x ∧ b ≠ x ∧ y = x then some (a, b) else none
  | _ => none

/-- The condition `b c - a d ≠ 0`. -/
def Cond.saysIndependent (a b c d : String) : Cond → Bool
  | .ne (.app2 .add (.app2 .mul (.var b') (.var c'))
      (.app2 .mul (.app2 .mul (.int k) (.var a')) (.var d'))) (.int 0) =>
    decide (k = -1 ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d')
  | _ => false

/-- `a + b x` and `c + d x` with `b c - a d ≠ 0`. -/
def TwoLinear (cs : List Cond) (x : String) (A C : Expr) : Bool :=
  match Linear x A, Linear x C with
  | some (a, b), some (c, d) => cs.any (Cond.saysIndependent a b c d)
  | _, _ => false

/-- The product of the two expressions is `k (a + b x)^p (c + d x)^q` or `(a + b x)/(c + d x)`. -/
def TwoPowers (cs : List Cond) (x : String) : Expr → Expr → Bool
  | .app2 .mul k (.pow A p), .pow C q => FreeOf x k && Nonzero cs k && FreeOf x p && Nonzero cs p &&
      FreeOf x q && Nonzero cs q && TwoLinear cs x A C
  | A, .pow C (.int k) => decide (k = -1) && TwoLinear cs x A C
  | _, _ => false

/-- The condition `n ≠ 1`. -/
def Cond.saysNotOne (n : String) : Cond → Bool
  | .ne (.var m) (.int 1) => decide (m = n)
  | _ => false

/-- See the head of the file. -/
def Moves (cs : List Cond) (x : String) : Expr → Bool
  | .var y => decide (y = x)
  | .app2 .add a b => (FreeOf x a && Moves cs x b) || (Moves cs x a && FreeOf x b)
  | .app2 .mul a b => (FreeOf x a && Nonzero cs a && Moves cs x b) ||
      (Moves cs x a && FreeOf x b && Nonzero cs b) || TwoPowers cs x a b
  | .pow a p => (Moves cs x a && FreeOf x p && Nonzero cs p) || match a with
    | .var n => decide (n ≠ x) && cs.any (Cond.saysNotOne n) && Moves cs x p
    | _ => false
  | _ => false

variable {E : Ext ℂ} {env : String → ℂ} {x : String} {cs : List Cond} {t : ℂ}

theorem evalF_freeOf (v : ℂ) : ∀ e : Expr, FreeOf x e = true →
    evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) e =
      evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env e
  | .var y, h => by simpa [evalF] using Function.update_of_ne (of_decide_eq_true h) v env
  | .int _, _ => rfl
  | .app2 o a b, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have h3 := evalF_freeOf v a h1
    have h4 := evalF_freeOf v b h2
    cases o <;> simp only [evalF, h3, h4]
  | .pow a b, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    simp only [evalF, evalF_freeOf v a h1, evalF_freeOf v b h2]

theorem evalF_factor {n : String} : ∀ e : Expr, HasFactor n e = true →
    evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env e ≠ 0 → env n ≠ 0
  | .var m, h, h0 => by
    obtain rfl : m = n := of_decide_eq_true h
    exact h0
  | .app2 .mul a b, h, h0 =>
    (Bool.or_eq_true_iff.1 h).elim (fun h => evalF_factor a h (left_ne_zero_of_mul h0))
      fun h => evalF_factor b h (right_ne_zero_of_mul h0)

theorem evalF_nonzero
    (hcs : ∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) :
    ∀ e : Expr, Nonzero cs e = true →
      evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env e ≠ 0
  | .var n, h => by
    obtain ⟨c, hc, h⟩ := List.any_eq_true.1 h
    unfold Cond.saysNonzero at h
    split at h
    · exact evalF_factor _ h (by simpa [evalF] using (hcs _ hc).2.2)
    · cases h
  | .int k, h => by simpa [evalF] using of_decide_eq_true h
  | .app2 .mul a b, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact mul_ne_zero (evalF_nonzero hcs a h1) (evalF_nonzero hcs b h2)

theorem Varies.not_const {f : ℂ → ℂ} (h : Varies t f) (c : ℂ) : ¬∀ᶠ v in 𝓝 t, f v = c := by
  intro hc
  obtain ⟨f', h⟩ := h
  obtain ⟨s, hs, hs'⟩ := (h.and (nhdsWithin_le_nhds (eventually_eventually_nhds.2 hc))).exists
  exact hs.2 (hs.1.unique ((hasDerivAt_const s c).congr_of_eventuallyEq hs'))

/-- A power with a constant exponent other than 0. At a zero of the base the exponent is a
nonnegative integer. -/
theorem moves_pow {f : ℂ → ℂ} {p : ℂ} (hp : p ≠ 0) (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ f v)
    (hf : Varies t f) (h : ∀ᶠ v in 𝓝 t, (∃ n : ℤ, p = n ∧ (n < 0 → f v ≠ 0)) ∨
      (f v ∈ Complex.slitPlane ∨ (f v ≠ 0 ∧ ∃ k : ℤ, p = k))) :
    (∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => f v ^ p) v) ∧ Varies t fun v => f v ^ p := by
  have h1 : ∀ v, f v ≠ 0 → ((∃ n : ℤ, p = n ∧ (n < 0 → f v ≠ 0)) ∨
      (f v ∈ Complex.slitPlane ∨ (f v ≠ 0 ∧ ∃ k : ℤ, p = k))) →
      (f v ∈ Complex.slitPlane ∨ (f v ≠ 0 ∧ ∃ k : ℤ, p = k)) := fun v h0 h =>
    h.elim (fun ⟨n, h, _⟩ => .inr ⟨h0, n, h⟩) id
  constructor
  · filter_upwards [hd, h] with v hv h
    by_cases h0 : f v = 0
    · obtain ⟨n, rfl, hn⟩ : ∃ n : ℤ, p = n ∧ (n < 0 → f v ≠ 0) :=
        h.resolve_right fun h => h.elim (fun h => Complex.slitPlane_ne_zero h h0) (·.1 h0)
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 fun h => hn h h0)
      simpa using hv.fun_pow k
    · exact ((PowerCalc.complex.deriv _ _ (h1 v h0 h)).comp v hv.hasDerivAt).differentiableAt
  · have hn := hf.not_const (f t)
    obtain ⟨f', hf'⟩ := hf
    refine ⟨fun v => p * f v ^ (p - 1) * f' v, ?_⟩
    filter_upwards [hf', nhdsWithin_le_nhds h, eventually_ne_of_nonconstant hd hn 0]
      with v hv hdv h0
    exact ⟨(PowerCalc.complex.deriv _ _ (h1 v h0 hdv)).comp v hv.1,
      mul_ne_zero (mul_ne_zero hp (by simp [Complex.cpow_eq_zero_iff, h0])) hv.2⟩

/-- A power with a constant exponent is differentiable where it has a value. -/
theorem differentiable_pow {f : ℂ → ℂ} {p : ℂ} (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ f v)
    (h : ∀ᶠ v in 𝓝 t, (∃ n : ℤ, p = n ∧ (n < 0 → f v ≠ 0)) ∨
      (f v ∈ Complex.slitPlane ∨ (f v ≠ 0 ∧ ∃ k : ℤ, p = k))) :
    ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => f v ^ p) v := by
  filter_upwards [hd, h] with v hv h
  rcases h with ⟨n, rfl, hn⟩ | h
  · simp only [Complex.cpow_intCast]
    exact hv.zpow ((em (f v = 0)).elim (fun h0 => .inr (not_lt.1 fun h => hn h h0)) .inl)
  · exact ((PowerCalc.complex.deriv _ _ h).comp v hv.hasDerivAt).differentiableAt

theorem linear_ne_zero {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : ∀ᶠ v in 𝓝[≠] t, a + b * v ≠ 0 := by
  by_cases hb : b = 0
  · exact .of_forall fun v => by simpa [hb] using h
  · have h0 : ∀ᶠ v in 𝓝[≠] t, v ≠ -a / b := by
      rcases eq_or_ne t (-a / b) with rfl | h
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
    exact h0.mono fun v hv h => hv ((eq_div_iff hb).2 (by linear_combination h))

/-- `(a + b v)^p (c + d v)^q`; the numerator of its logarithmic derivative is a linear function that
is not 0 everywhere. -/
theorem moves_two_powers {a b c d p q : ℂ} (h : b * c + -1 * a * d ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (h1 : ∀ᶠ v in 𝓝 t, (∃ n : ℤ, p = n ∧ (n < 0 → a + b * v ≠ 0)) ∨
      (a + b * v ∈ Complex.slitPlane ∨ (a + b * v ≠ 0 ∧ ∃ k : ℤ, p = k)))
    (h2 : ∀ᶠ v in 𝓝 t, (∃ n : ℤ, q = n ∧ (n < 0 → c + d * v ≠ 0)) ∨
      (c + d * v ∈ Complex.slitPlane ∨ (c + d * v ≠ 0 ∧ ∃ k : ℤ, q = k))) :
    (∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (a + b * v) ^ p * (c + d * v) ^ q) v) ∧
      Varies t fun v => (a + b * v) ^ p * (c + d * v) ^ q := by
  have hl : ∀ a b v : ℂ, HasDerivAt (fun v => a + b * v) (b * 1) v := fun a b v =>
    ((hasDerivAt_id' v).const_mul b).const_add a
  constructor
  · filter_upwards [differentiable_pow (.of_forall fun v => (hl a b v).differentiableAt) h1,
      differentiable_pow (.of_forall fun v => (hl c d v).differentiableAt) h2] with v h3 h4
    exact h3.fun_mul h4
  · refine ⟨fun v => (a + b * v) ^ p * (c + d * v) ^ q * (((p * b * c + q * d * a) +
      (p + q) * b * d * v) * ((a + b * v) * (c + d * v))⁻¹), ?_⟩
    have hN : p * b * c + q * d * a ≠ 0 ∨ (p + q) * b * d ≠ 0 := by
      by_contra hn
      simp only [not_or, not_not, mul_eq_zero] at hn
      obtain ⟨h3, (h4 | rfl) | rfl⟩ := hn
      · exact mul_ne_zero hp h (by linear_combination h3 - a * d * h4)
      · exact mul_ne_zero hq h (by linear_combination -h3)
      · exact mul_ne_zero hp h (by linear_combination h3)
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, linear_ne_zero hN,
      linear_ne_zero (a := a) (b := b) (not_and_or.1 fun h' => h (by simp [h'.1, h'.2])),
      linear_ne_zero (a := c) (b := d) (not_and_or.1 fun h' => h (by simp [h'.1, h'.2]))]
      with v hv hw hN hA hC
    have k1 := (PowerCalc.complex.deriv _ _ (hv.elim (fun ⟨n, h, _⟩ => .inr ⟨hA, n, h⟩) id)).comp v
      (hl a b v)
    have k2 := (PowerCalc.complex.deriv _ _ (hw.elim (fun ⟨n, h, _⟩ => .inr ⟨hC, n, h⟩) id)).comp v
      (hl c d v)
    refine ⟨(k1.fun_mul k2).congr_deriv ?_, mul_ne_zero
      (mul_ne_zero (by simp [Complex.cpow_eq_zero_iff, hA])
        (by simp [Complex.cpow_eq_zero_iff, hC]))
      (mul_ne_zero hN (inv_ne_zero (mul_ne_zero hA hC)))⟩
    change p * (a + b * v) ^ (p - 1) * (b * 1) * (c + d * v) ^ q +
      (a + b * v) ^ p * (q * (c + d * v) ^ (q - 1) * (d * 1)) = _
    rw [Complex.cpow_sub _ _ hA, Complex.cpow_sub _ _ hC, Complex.cpow_one, Complex.cpow_one,
      show p * b * c + q * d * a + (p + q) * b * d * v = p * b * (c + d * v) + q * d * (a + b * v)
        by ring]
    generalize (a + b * v) ^ p = X, (c + d * v) ^ q = Y
    generalize a + b * v = A, c + d * v = C at hA hC ⊢
    field_simp

theorem linear_eq {A : Expr} {a b : String} (h : Linear x A = some (a, b)) :
    A = .app2 .add (.var a) (.app2 .mul (.var b) (.var x)) ∧ a ≠ x ∧ b ≠ x := by
  unfold Linear at h
  split at h
  · split at h
    · rename_i h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by rw [h1.2.2], h1.1, h1.2.1⟩
    · cases h
  · cases h

theorem two_linear
    (hcs : ∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c)
    {A C : Expr} (h : TwoLinear cs x A C = true) : ∃ a b c d : ℂ, b * c + -1 * a * d ≠ 0 ∧
      (∀ v, evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) A =
        a + b * v) ∧
      ∀ v, evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) C =
        c + d * v := by
  unfold TwoLinear at h
  split at h
  · rename_i a b c d h1 h2
    obtain ⟨rfl, ha, hb⟩ := linear_eq h1
    obtain ⟨rfl, hc, hd⟩ := linear_eq h2
    refine ⟨env a, env b, env c, env d, ?_, fun v => by
      simp [evalF, Function.update_of_ne ha, Function.update_of_ne hb], fun v => by
      simp [evalF, Function.update_of_ne hc, Function.update_of_ne hd]⟩
    obtain ⟨k, hk, h3⟩ := List.any_eq_true.1 h
    unfold Cond.saysIndependent at h3
    split at h3
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := of_decide_eq_true h3
      simpa [evalF] using (hcs _ hk).2.2
    · cases h3
  · cases h

/-- A power of a constant other than 1. The constant is off the cut, because an exponent that varies
is not always an integer. -/
theorem moves_const_pow {f : ℂ → ℂ} {F : ℂ} (hF : F ≠ 1)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ f v) (hf : Varies t f)
    (h : ∀ᶠ v in 𝓝 t, (∃ n : ℤ, f v = n ∧ (n < 0 → F ≠ 0)) ∨
      (F ∈ Complex.slitPlane ∨ (F ≠ 0 ∧ ∃ k : ℤ, f v = k))) :
    (∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => F ^ f v) v) ∧ Varies t fun v => F ^ f v := by
  have hs : F ∈ Complex.slitPlane := by
    by_contra hs
    refine hf.not_const (f t) (eventually_const_of_int hd.self_of_nhds.continuousAt ?_)
    exact h.mono fun v h => h.elim (fun ⟨n, h, _⟩ => ⟨n, h⟩) fun h => (h.resolve_left hs).2
  exact ⟨hd.mono fun v h => ((Complex.hasStrictDerivAt_const_cpow
    (.inl (Complex.slitPlane_ne_zero hs))).hasDerivAt.comp v h.hasDerivAt).differentiableAt,
    hf.const_pow hF (.of_forall fun _ => .inl hs)⟩

/-- **The check is sound.** -/
theorem moves_sound
    (hcs : ∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) :
    ∀ e : Expr, Moves cs x e = true →
      (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env x v) e) →
      (∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => evalF (Interp.complex.withExt E)
        (PowerExt.complexWith E) (Function.update env x v) e) v) ∧
      Varies t fun v => evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env x v) e
  | .var y, h, _ => by
    obtain rfl : y = x := of_decide_eq_true h
    simp only [evalF, Function.update_self]
    exact ⟨.of_forall fun v => differentiableAt_id, .var t⟩
  | .app2 .add a b, h, hd => by
    simp only [Moves, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [evalF]
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · obtain ⟨h3, h4⟩ := moves_sound hcs b h2 (hd.mono fun v h => h.2)
      simp only [fun v => evalF_freeOf (E := E) (env := env) v a h1]
      exact ⟨h3.mono fun v h => h.const_add _, h4.const_add _⟩
    · obtain ⟨h3, h4⟩ := moves_sound hcs a h2 (hd.mono fun v h => h.1)
      simp only [fun v => evalF_freeOf (E := E) (env := env) v b h1]
      exact ⟨h3.mono fun v h => h.add_const _, (h4.const_add _).congr fun v => add_comm _ _⟩
  | .app2 .mul a b, h, hd => by
    simp only [Moves, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [evalF]
    rcases h with (⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h2, h1⟩, h0⟩) | h
    · obtain ⟨h3, h4⟩ := moves_sound hcs b h2 (hd.mono fun v h => h.2)
      simp only [fun v => evalF_freeOf (E := E) (env := env) v a h1]
      exact ⟨h3.mono fun v h => h.const_mul _, h4.const_mul (evalF_nonzero hcs a h0)⟩
    · obtain ⟨h3, h4⟩ := moves_sound hcs a h2 (hd.mono fun v h => h.1)
      simp only [fun v => evalF_freeOf (E := E) (env := env) v b h1]
      exact ⟨h3.mono fun v h => h.mul_const _,
        (h4.const_mul (evalF_nonzero hcs b h0)).congr fun v => mul_comm _ _⟩
    · have hi : ∀ {p B : ℂ} {T T' : Prop}, T ∧ ((T' ∧ ∃ n : ℤ, intValue? p = some n ∧ (n < 0 → B ≠ 0)) ∨
          (B ∈ Complex.slitPlane ∨ (B ≠ 0 ∧ ∃ k : ℤ, p = k))) →
          (∃ n : ℤ, p = n ∧ (n < 0 → B ≠ 0)) ∨
            (B ∈ Complex.slitPlane ∨ (B ≠ 0 ∧ ∃ k : ℤ, p = k)) := fun h =>
        h.2.imp_left fun ⟨_, n, h5, h6⟩ => ⟨n, (intValue?_eq _ _).1 h5, h6⟩
      unfold TwoPowers at h
      split at h
      · rename_i k A p C q
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
        obtain ⟨a, b, c, d, h8, hA, hC⟩ := two_linear hcs h7
        have hk := evalF_nonzero hcs k h2
        simp only [DefinedF, evalF, hA, hC, fun v => evalF_freeOf (E := E) (env := env) v k h1,
          fun v => evalF_freeOf (E := E) (env := env) v p h3,
          fun v => evalF_freeOf (E := E) (env := env) v q h5] at hd ⊢
        obtain ⟨h9, h10⟩ := moves_two_powers h8 (evalF_nonzero hcs p h4) (evalF_nonzero hcs q h6)
          (hd.mono fun v h => hi h.1.2.2) (hd.mono fun v h => hi h.2.2)
        have he : ∀ v, evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env k *
            (a + b * v) ^ evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env p *
            (c + d * v) ^ evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env q =
            evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env k *
            ((a + b * v) ^ evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env p *
            (c + d * v) ^ evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env q) :=
          fun v => mul_assoc _ _ _
        exact ⟨h9.mono fun v h => (h.const_mul _).congr_of_eventuallyEq (.of_forall he),
          (h10.const_mul hk).congr he⟩
      · rename_i A C k _
        obtain ⟨h1, h7⟩ := Bool.and_eq_true_iff.1 h
        obtain rfl := of_decide_eq_true h1
        obtain ⟨a, b, c, d, h8, hA, hC⟩ := two_linear hcs h7
        simp only [DefinedF, evalF, hA, hC] at hd ⊢
        have hm1 : ∀ z : ℂ, (PowerExt.complexWith E).pow z ((-1 : ℤ) : ℂ) = z⁻¹ := fun z => by
          simpa using (PowerCalc.complexWith E).pow_neg_one z
        have h9 : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 := hd.mono fun v h =>
          (hi h.2.2).elim (fun ⟨n, h, h'⟩ => h' (by
            obtain rfl : n = -1 := by exact_mod_cast h.symm
            decide)) fun h => h.elim Complex.slitPlane_ne_zero (·.1)
        have hl : ∀ a b v : ℂ, DifferentiableAt ℂ (fun v => a + b * v) v := fun a b v =>
          (((hasDerivAt_id' v).const_mul b).const_add a).differentiableAt
        refine ⟨h9.mono fun v h => ?_, (Varies.moebius (by simpa using h8) h9).congr fun v => ?_⟩
        · simp only [hm1]
          exact (hl a b v).fun_mul ((hl c d v).fun_inv h)
        · simp only [hm1]
      · cases h
  | .pow a p, h, hd => by
    simp only [Moves, Bool.or_eq_true] at h
    have hi : ∀ {p B : ℂ} {T : Prop}, ((T ∧ ∃ n : ℤ, intValue? p = some n ∧ (n < 0 → B ≠ 0)) ∨
        (B ∈ Complex.slitPlane ∨ (B ≠ 0 ∧ ∃ k : ℤ, p = k))) →
        (∃ n : ℤ, p = n ∧ (n < 0 → B ≠ 0)) ∨
          (B ∈ Complex.slitPlane ∨ (B ≠ 0 ∧ ∃ k : ℤ, p = k)) := fun h =>
      h.imp_left fun ⟨_, n, h5, h6⟩ => ⟨n, (intValue?_eq _ _).1 h5, h6⟩
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h2, h1⟩, h0⟩ := h
      obtain ⟨h3, h4⟩ := moves_sound hcs a h2 (hd.mono fun v h => h.1)
      simp only [evalF, fun v => evalF_freeOf (E := E) (env := env) v p h1]
      refine moves_pow (evalF_nonzero hcs p h0) h3 h4 (hd.mono fun v h => ?_)
      have h := h.2.2
      rw [evalF_freeOf v p h1] at h
      exact hi h
    · split at h
      · rename_i n
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨h0, h1⟩, h2⟩ := h
        have h0 := of_decide_eq_true h0
        obtain ⟨k, hk, h1⟩ := List.any_eq_true.1 h1
        have hF : env n ≠ 1 := by
          unfold Cond.saysNotOne at h1
          split at h1
          · obtain rfl := of_decide_eq_true h1
            simpa [evalF] using (hcs _ hk).2.2
          · cases h1
        obtain ⟨h3, h4⟩ := moves_sound hcs p h2 (hd.mono fun v h => h.2.1)
        simp only [DefinedF, evalF, Function.update_of_ne h0] at hd ⊢
        exact moves_const_pow hF h3 h4 (hd.mono fun v h => hi h.2.2)
      · cases h

/-- An entry of `CRule.offCutComplex` whose cut is thin by its shape: the argument of a logarithm
in `F`, or `1 + z²` for the argument `z` of an arctangent in `F`. A constant factor of the argument
of a
logarithm is not zero, because the logarithm has a value. -/
def ThinShape (cs : List Cond) (x : String) (F : Expr) : Expr → Bool
  | .app2 .add (.int 1) (.pow z (.int 2)) => Moves cs x z && Within z F
  | .app2 .mul c e => (Moves cs x (.app2 .mul c e) && Within (.app2 .mul c e) F) ||
      (FreeOf x c && Moves cs x e && Within (.app1 .ln (.app2 .mul c e)) F)
  | e => Moves cs x e && Within e F

/-- **Cuts that are thin by their shape**; `by decide` proves the hypothesis. -/
theorem cutThin_of_moves {F : Expr} {es : List Expr} (h : es.all (ThinShape cs x F) = true) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F es :=
  cutThin_of_varies fun env hcs t hF e he => by
    have h1 := List.all_eq_true.1 h e he
    unfold ThinShape at h1
    split at h1
    · rename_i z
      rw [Bool.and_eq_true] at h1
      have h2 := hF.mono fun _ hd => (definedF_within F h1.2).1 hd
      obtain ⟨h3, h4⟩ := moves_sound hcs z h1.1 h2
      refine ⟨h2.mono fun v h => ⟨trivial, h, trivial, .inl ⟨rfl, 2, ?_, by simp⟩⟩,
        (Varies.one_add_sq h3 (h4.not_const _)).congr fun v => ?_⟩
      · exact (intValue?_eq _ _).2 (by simp [evalF])
      · simp [evalF, (PowerCalc.complexWith E).pow_two]
    · rename_i c e
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
      rcases h1 with h1 | ⟨⟨hc, he⟩, hw⟩
      · have h2 := hF.mono fun _ hd => (definedF_within F h1.2).1 hd
        exact ⟨h2, (moves_sound hcs _ h1.1 h2).2⟩
      · have h2 := hF.mono fun _ hd => (definedF_within F hw).1 hd
        have h3 := h2.self_of_nhds.2
        have h4 := (moves_sound hcs e he (h2.mono fun v h => h.1.2)).2
        refine ⟨h2.mono fun v h => h.1, ?_⟩
        simp only [evalF, fun v => evalF_freeOf (E := E) (env := env) v c hc]
        refine h4.const_mul fun h0 => h3 ?_
        simp only [evalF, evalF_freeOf t c hc, h0, zero_mul]
    · rw [Bool.and_eq_true] at h1
      have h2 := hF.mono fun _ hd => (definedF_within F h1.2).1 hd
      exact ⟨h2, (moves_sound hcs e h1.1 h2).2⟩

/-- One more cut, on which the expressions of the other cuts may depend. -/
theorem cutThin_cons {F e : Expr} {es : List Expr}
    (h1 : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F es)
    (h2 : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs (cutAway F es) [e]) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F (e :: es) :=
  fun env hc t ht => frequently_nhds_iff.2 fun U hU hUo => by
    obtain ⟨s, hs, h3⟩ := frequently_nhds_iff.1 (h1 env hc t ht) U hU hUo
    exact frequently_nhds_iff.1 (h2 env hc s h3) U hs hUo

/-- The cuts of `ln (k (ln z)^p)`: those of the inner and of the outer logarithm. -/
theorem cutThin_ln_pow {F z k p : Expr} (h1 : [z].all (ThinShape cs x F) = true)
    (h2 : (Moves cs x z && FreeOf x k && Nonzero cs k && FreeOf x p && Nonzero cs p &&
      Within (.app2 .mul k (.pow (.app1 .ln z) p)) F) = true) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F
      [.app2 .mul k (.pow (.app1 .ln z) p), z] :=
  cutThin_cons (cutThin_of_moves h1) <| cutThin_of_varies fun env hcs t hF e he => by
    obtain rfl := List.mem_singleton.1 he
    simp only [Bool.and_eq_true] at h2
    obtain ⟨⟨⟨⟨⟨hz, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h2
    have hF := hF.mono fun _ h => (definedF_cutAway_complex F [z]).1 h
    have h8 := hF.mono fun _ h => (definedF_within F h7).1 h.1
    have h9 := hF.mono fun _ h => h.2 z (List.mem_singleton_self z)
    obtain ⟨hd, hv⟩ := moves_sound hcs z hz (h9.mono fun _ h => h.1)
    have hL : ∀ w ∈ Complex.slitPlane, HasDerivAt Complex.log w⁻¹ w := fun w h =>
      Complex.hasDerivAt_log h
    refine ⟨h8, ?_⟩
    simp only [DefinedF, evalF, fun v => evalF_freeOf (E := E) (env := env) v k h3,
      fun v => evalF_freeOf (E := E) (env := env) v p h5] at h8 ⊢
    refine (moves_pow (evalF_nonzero hcs p h6) ?_ (hv.comp (g := Complex.log)
      (g' := fun w => w⁻¹) (h9.mono fun v h => ⟨hL _ h.2, inv_ne_zero
        (Complex.slitPlane_ne_zero h.2)⟩)) (h8.mono fun v h => ?_)).2.const_mul
      (evalF_nonzero hcs k h4)
    · filter_upwards [hd, h9] with v h h'
      exact ((hL _ h'.2).comp v h.hasDerivAt).differentiableAt
    · exact h.2.2.2.imp_left fun ⟨_, n, h5, h6⟩ => ⟨n, (intValue?_eq _ _).1 h5, h6⟩

end OSR.Toolkit
