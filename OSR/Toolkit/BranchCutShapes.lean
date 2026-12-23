module

public import OSR.Toolkit.BranchCutPoints
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Expressions that vary, by a check on their shape

`Moves cs x e` checks that `e` is made from `x` with sums, products, and powers in which every other
part is free of `x`, every factor and every exponent is not zero by the conditions `cs`. Such an
expression varies near every point near which it is defined, so its branch cut is a thin set
(`cutThin_of_moves`). `by decide` proves the check for the arguments of most logarithms and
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

/-- See the head of the file. -/
def Moves (cs : List Cond) (x : String) : Expr → Bool
  | .var y => decide (y = x)
  | .app2 .add a b => (FreeOf x a && Moves cs x b) || (Moves cs x a && FreeOf x b)
  | .app2 .mul a b => (FreeOf x a && Nonzero cs a && Moves cs x b) ||
      (Moves cs x a && FreeOf x b && Nonzero cs b)
  | .pow a p => Moves cs x a && FreeOf x p && Nonzero cs p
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
    rcases h with ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h2, h1⟩, h0⟩
    · obtain ⟨h3, h4⟩ := moves_sound hcs b h2 (hd.mono fun v h => h.2)
      simp only [fun v => evalF_freeOf (E := E) (env := env) v a h1]
      exact ⟨h3.mono fun v h => h.const_mul _, h4.const_mul (evalF_nonzero hcs a h0)⟩
    · obtain ⟨h3, h4⟩ := moves_sound hcs a h2 (hd.mono fun v h => h.1)
      simp only [fun v => evalF_freeOf (E := E) (env := env) v b h1]
      exact ⟨h3.mono fun v h => h.mul_const _,
        (h4.const_mul (evalF_nonzero hcs b h0)).congr fun v => mul_comm _ _⟩
  | .pow a p, h, hd => by
    simp only [Moves, Bool.and_eq_true] at h
    obtain ⟨⟨h2, h1⟩, h0⟩ := h
    obtain ⟨h3, h4⟩ := moves_sound hcs a h2 (hd.mono fun v h => h.1)
    simp only [evalF, fun v => evalF_freeOf (E := E) (env := env) v p h1]
    refine moves_pow (evalF_nonzero hcs p h0) h3 h4 (hd.mono fun v h => ?_)
    have h := h.2.2
    rw [evalF_freeOf v p h1] at h
    exact h.imp_left fun ⟨_, n, h5, h6⟩ => ⟨n, (intValue?_eq _ _).1 h5, h6⟩

/-- An entry of `CRule.offCutComplex` whose cut is thin by its shape: the argument of a logarithm
in `F`, or `1 + z²` for the argument `z` of an arctangent in `F`. A constant factor of the argument of a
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

end OSR.Toolkit
