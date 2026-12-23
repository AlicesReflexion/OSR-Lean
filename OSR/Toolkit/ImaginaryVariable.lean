module

public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Rules with the imaginary unit

`imaginaryVar z e` is `e` with the variable `z` in place of the head `nums1#i`.  A rule with the
head holds over ℂ if the rule with the variable holds under the condition `z ^ 2 = -1`
(`antiderivRecHoldsF_imaginary`), and that rule has no head, so `Laws.reduction` applies to it.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `z` in place of the imaginary unit. -/
def imaginaryVar (z : String) : Expr → Expr
  | .app1 o a => .app1 o (imaginaryVar z a)
  | .app2 o a b => .app2 o (imaginaryVar z a) (imaginaryVar z b)
  | .pow a b => .pow (imaginaryVar z a) (imaginaryVar z b)
  | .head s as => if s = ⟨"nums1", "i"⟩ ∧ as = .nil then .var z else .head s as
  | e => e

/-- The only head in `e` is the imaginary unit, and `z` does not occur. -/
def imaginaryOnly (z : String) : Expr → Bool
  | .var n => n ≠ z
  | .int _ | .const _ => true
  | .app1 _ a => imaginaryOnly z a
  | .app2 _ a b | .pow a b => imaginaryOnly z a && imaginaryOnly z b
  | .head s as => s = ⟨"nums1", "i"⟩ ∧ as = .nil
  | _ => false

/-- `imaginaryVar` for a condition. -/
def imaginaryCond (z : String) : Cond → Cond
  | .ne a b => .ne (imaginaryVar z a) (imaginaryVar z b)
  | .gt a b => .gt (imaginaryVar z a) (imaginaryVar z b)
  | .eq a b => .eq (imaginaryVar z a) (imaginaryVar z b)
  | .ge a b => .ge (imaginaryVar z a) (imaginaryVar z b)
  | .int a => .int (imaginaryVar z a)
  | .nint a => .nint (imaginaryVar z a)
  | .rat a => .rat (imaginaryVar z a)
  | .nrat a => .nrat (imaginaryVar z a)
  | .or c d => .or (imaginaryCond z c) (imaginaryCond z d)
  | c => c

/-- `imaginaryOnly` for a condition. -/
def imaginaryOnlyCond (z : String) : Cond → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => imaginaryOnly z a && imaginaryOnly z b
  | .int a | .nint a | .rat a | .nrat a => imaginaryOnly z a
  | .or c d => imaginaryOnlyCond z c && imaginaryOnlyCond z d
  | .pred _ _ _ _ | .defined _ => false

/-- The rule with `z` in place of the imaginary unit, and the condition `z ^ 2 = -1`. -/
def _root_.OSR.Calculus.CRule.imaginaryVar (r : CRule) (z : String) : CRule := { r with
  body := FractionalPower.imaginaryVar z r.body
  result := FractionalPower.imaginaryVar z r.result
  integrals := r.integrals.map fun i => (i.1, FractionalPower.imaginaryVar z i.2)
  conditions := .eq (.pow (.var z) (.int 2)) (.int (-1)) :: r.conditions.map (imaginaryCond z) }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} {z : String}
  {ι : 𝕜} {A B : String → 𝕜}

/-- `B` has the value `ι` for `z`, and the values of `A` for the other variables. -/
structure ImaginaryAt (ι : 𝕜) (z : String) (A B : String → 𝕜) : Prop where
  value : B z = ι
  other : ∀ m, m ≠ z → B m = A m

theorem ImaginaryAt.eval (hι : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (S : ImaginaryAt ι z A B) :
    ∀ {e : Expr}, imaginaryOnly z e = true → evalF I P A e = evalF I P B (imaginaryVar z e)
  | .var n, h => (S.other n (by simpa [imaginaryOnly] using h)).symm
  | .int _, _ | .const .pi, _ => rfl
  | .head s as, h => by
    obtain ⟨rfl, rfl⟩ : s = ⟨"nums1", "i"⟩ ∧ as = .nil := by simpa [imaginaryOnly] using h
    simp [imaginaryVar, evalF, evalArgsF, hι, S.value]
  | .app1 o a, h => by
    have := S.eval hι (e := a) h
    cases o <;> simp only [imaginaryVar, evalF, this]
  | .app2 o a b, h => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [imaginaryOnly] using h
    have h₁ := S.eval hι ha
    have h₂ := S.eval hι hb
    cases o <;> simp only [imaginaryVar, evalF, h₁, h₂]
  | .pow a b, h => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [imaginaryOnly] using h
    simp only [imaginaryVar, evalF, S.eval hι ha, S.eval hι hb]

theorem ImaginaryAt.definedF (hι : I.ext.head ⟨"nums1", "i"⟩ [] = ι)
    (hd : I.ext.headDefined ⟨"nums1", "i"⟩ []) (S : ImaginaryAt ι z A B) :
    ∀ {e : Expr}, imaginaryOnly z e = true → (e.closed = true → (imaginaryVar z e).closed = true) ∧
      ((imaginaryVar z e).closed = true → e.closed = true) ∧
      (DefinedF I P A e ↔ DefinedF I P B (imaginaryVar z e))
  | .var _, _ | .int _, _ | .const _, _ => ⟨id, id, Iff.rfl⟩
  | .head s as, h => by
    obtain ⟨rfl, rfl⟩ : s = ⟨"nums1", "i"⟩ ∧ as = .nil := by simpa [imaginaryOnly] using h
    simp [imaginaryVar, DefinedF, DefinedArgsF, evalArgsF, hd, Expr.closed]
  | .app1 o a, h => by
    obtain ⟨c₁, c₂, h₁⟩ := S.definedF hι hd (e := a) h
    have h₂ := S.eval (P := P) hι (e := a) h
    refine ⟨c₁, c₂, ?_⟩
    cases o <;> simp only [imaginaryVar, DefinedF, h₁, h₂]
  | .app2 o a b, h => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [imaginaryOnly] using h
    obtain ⟨c₁, c₂, h₁⟩ := S.definedF hι hd ha
    obtain ⟨c₃, c₄, h₂⟩ := S.definedF hι hd hb
    have h₃ := S.eval (P := P) hι ha
    have h₄ := S.eval (P := P) hι hb
    refine ⟨?_, ?_, ?_⟩
    · simp only [imaginaryVar, Expr.closed, Bool.and_eq_true]; exact And.imp c₁ c₃
    · simp only [imaginaryVar, Expr.closed, Bool.and_eq_true]; exact And.imp c₂ c₄
    · cases o <;> simp only [imaginaryVar, DefinedF, h₁, h₂, h₃, h₄]
  | .pow a b, h => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [imaginaryOnly] using h
    obtain ⟨c₁, c₂, h₁⟩ := S.definedF hι hd ha
    obtain ⟨c₃, c₄, h₂⟩ := S.definedF hι hd hb
    have h₃ := S.eval (P := P) hι ha
    have h₄ := S.eval (P := P) hι hb
    have c : (imaginaryVar z b).closed = b.closed := Bool.eq_iff_iff.2 ⟨c₄, c₃⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [imaginaryVar, Expr.closed, Bool.and_eq_true]; exact And.imp c₁ c₃
    · simp only [imaginaryVar, Expr.closed, Bool.and_eq_true]; exact And.imp c₂ c₄
    · simp only [imaginaryVar, DefinedF, h₁, h₂, h₃, h₄, c]

theorem ImaginaryAt.condF (hι : I.ext.head ⟨"nums1", "i"⟩ [] = ι)
    (hd : I.ext.headDefined ⟨"nums1", "i"⟩ []) (S : ImaginaryAt ι z A B) :
    ∀ {c : Cond}, imaginaryOnlyCond z c = true → CondF I P A c → CondF I P B (imaginaryCond z c)
  | .or c d, h, h' => by
    obtain ⟨hc, hd'⟩ : _ ∧ _ := by simpa [imaginaryOnlyCond] using h
    exact h'.imp (S.condF hι hd hc) (S.condF hι hd hd')
  | .ne a b, h, h' | .gt a b, h, h' | .eq a b, h, h' | .ge a b, h, h' => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [imaginaryOnlyCond] using h
    simpa only [imaginaryCond, CondF, (S.definedF (P := P) hι hd ha).2.2,
      (S.definedF (P := P) hι hd hb).2.2, S.eval (P := P) hι ha, S.eval (P := P) hι hb] using h'
  | .int a, h, h' | .nint a, h, h' | .rat a, h, h' | .nrat a, h, h' => by
    simpa only [imaginaryCond, CondF, (S.definedF (P := P) hι hd (e := a) h).2.2,
      S.eval (P := P) hι (e := a) h] using h'

/-- Euler's formula, for both square roots of `-1`. -/
structure EulerLaws (I : Interp 𝕜) : Prop where
  exp_mul : ∀ ι u : 𝕜, ι ^ 2 = -1 → I.exp (ι * u) = I.cos u + ι * I.sin u

theorem EulerLaws.exp (H : EulerLaws I) {u v : 𝕜} (hs : ι ^ 2 = -1) (h : v = ι * u) :
    I.exp v = I.cos u + ι * I.sin u := h ▸ H.exp_mul ι u hs

theorem EulerLaws.exp_neg (H : EulerLaws I) {u v : 𝕜} (hs : ι ^ 2 = -1) (h : v = -(ι * u)) :
    I.exp v = I.cos u - ι * I.sin u := by
  rw [h, ← neg_mul, H.exp_mul (-ι) u (by rw [neg_sq, hs]), neg_mul, sub_eq_add_neg]

theorem EulerLaws.complexWith (E : Ext ℂ) : EulerLaws (Interp.complex.withExt E) where
  exp_mul ι u hs := by
    show Complex.exp (ι * u) = Complex.cos u + ι * Complex.sin u
    have h : (ι - Complex.I) * (ι + Complex.I) = 0 := by linear_combination hs - Complex.I_sq
    rcases mul_eq_zero.1 h with h | h
    · rw [sub_eq_zero.1 h, mul_comm, Complex.exp_mul_I, mul_comm (Complex.sin u)]
    · rw [eq_neg_of_add_eq_zero_left h, show -Complex.I * u = -u * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring

/-- A rule with the imaginary unit follows from the rule with a variable `z`, `z ^ 2 = -1`. -/
theorem antiderivRecHoldsF_imaginary (K : PowerCalc I P) (hι : I.ext.head ⟨"nums1", "i"⟩ [] = ι)
    (hd : I.ext.headDefined ⟨"nums1", "i"⟩ []) (hs : ι ^ 2 = -1) {x : String} (r : CRule)
    (hz : z ≠ x ∧ z ∉ r.integrals.map (·.1))
    (ok : (r.conditions.all (imaginaryOnlyCond z) && imaginaryOnly z r.body &&
      imaginaryOnly z r.result && r.integrals.all fun i => imaginaryOnly z i.2) = true)
    (h : AntiderivRecHoldsF I P x (r.imaginaryVar z).conditions (r.imaginaryVar z).body
      (r.imaginaryVar z).result (r.imaginaryVar z).integrals) :
    AntiderivRecHoldsF I P x r.conditions r.body r.result r.integrals := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨okc, okF⟩, okG⟩, oki⟩ := ok
  intro env hc t hF
  have S0 : ImaginaryAt ι z env (Function.update env z ι) :=
    ⟨Function.update_self .., fun m hm => Function.update_of_ne hm ..⟩
  have S : ∀ v, ImaginaryAt ι z (Function.update env x v)
      (Function.update (Function.update env z ι) x v) := fun v =>
    ⟨by rw [Function.update_of_ne hz.1, Function.update_self], fun m hm => by
      by_cases hx : m = x
      · rw [hx, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hx, Function.update_of_ne hx, Function.update_of_ne hm]⟩
  have hn : (r.imaginaryVar z).integrals.map (·.1) = r.integrals.map (·.1) := by
    simp [CRule.imaginaryVar, Function.comp_def]
  have T : ∀ Φ v, ImaginaryAt ι z (recEnv env (r.integrals.map (·.1)) Φ x v)
      (recEnv (Function.update env z ι) (r.integrals.map (·.1)) Φ x v) := fun Φ v =>
    ⟨by simp only [recEnv, Function.update_of_ne hz.1, hz.2, if_false, Function.update_self],
      fun m hm => by
        by_cases hx : m = x
        · simp only [recEnv, hx, Function.update_self]
        · simp only [recEnv, Function.update_of_ne hx, Function.update_of_ne hm]⟩
  obtain ⟨h₁, h₂⟩ := h (Function.update env z ι) (fun c hc' => by
      rcases List.mem_cons.1 hc' with rfl | hc'
      · refine ⟨⟨trivial, trivial, .inl ⟨rfl, 2, by simp [evalF], fun h => absurd h (by decide)⟩⟩,
          trivial, ?_⟩
        have := K.pow_int ι 2
        simpa [evalF, hs] using this
      · obtain ⟨c, h, rfl⟩ := List.mem_map.1 hc'
        exact S0.condF hι hd (okc c h) (hc c h)) t
    (hF.mono fun v => ((S v).definedF hι hd okF).2.2.1)
  refine ⟨fun i hi => (h₁ _ (List.mem_map_of_mem hi)).mono fun v =>
    ((S v).definedF hι hd (oki i hi)).2.2.2, fun Φ hΦ => ?_⟩
  obtain ⟨h₃, h₄⟩ := h₂ Φ fun i hi => by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hi
    have := hΦ i hi'
    rwa [(S t).eval hι (oki i hi')] at this
  rw [hn] at h₃ h₄
  refine ⟨h₃.mono fun v => ((T Φ v).definedF hι hd okG).2.2.2, ?_⟩
  rw [(S t).eval hι okF]
  exact h₄.congr_of_eventuallyEq (.of_forall fun v => (T Φ v).eval hι okG)

/-- `antiderivRecHoldsF_imaginary` for the statement of a rule over ℂ. -/
theorem antiderivRecHoldsF_imaginary_complex {hs : List HeadSem} {E : Ext ℂ}
    (hE : E.Admits HeadSem.complex hs) (hi : Heads.imaginaryUnit ∈ hs) {x : String} (r : CRule)
    (hz : z ≠ x ∧ z ∉ r.integrals.map (·.1))
    (ok : (r.conditions.all (imaginaryOnlyCond z) && imaginaryOnly z r.body &&
      imaginaryOnly z r.result && r.integrals.all fun i => imaginaryOnly z i.2) = true)
    (h : AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) x
      (r.imaginaryVar z).conditions (r.imaginaryVar z).body (r.imaginaryVar z).result
      (r.imaginaryVar z).integrals) :
    AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) x r.conditions r.body
      r.result r.integrals :=
  antiderivRecHoldsF_imaginary (PowerCalc.complexWith E) (imaginaryUnit_complex hi hE).1
    (imaginaryUnit_complex hi hE).2 Complex.I_sq r hz ok h

end OSR.FractionalPower
