module

public import OSR.Toolkit.SubstitutionRule
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section

/-!
# Substitutions `y = T(a + k x) / δ` for a trigonometric or hyperbolic function `T`

`antiderivSubstHoldsF_frame` proves `∫ F dx = κ · (∫ H dy)[y = T(φ) / δ]`, where `φ = a + k x` and
`δ` is a value that does not depend on `x`.  At a point where `T' = 0` the statement still asks
that `H` is defined around `T(φ) / δ`.  This holds if `T` is an open map there: over ℂ always
(`OpenFn.complex_sin` and its siblings), over ℝ only where `T' ≠ 0`.

`FirstOrder` has the facts about `T` = sin, cos, sinh, cosh, with `T' = σ C`; `SecondOrder` those
about `T` = tan, cot, tanh, coth, with `T' = σ (1 + ρ T²)`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x N U : String}
  {cs : List Cond} {F H R φ δe κe : Expr} {env : String → 𝕜} {a k δ κ : 𝕜}

/-! ### The rule -/

/-- `E` has the values of `env`, except those of `x` and `N`. -/
def Off (env E : String → 𝕜) (x N : String) : Prop := ∀ m, m ≠ x → m ≠ N → E m = env m

omit [RCLike 𝕜] in
theorem Off.update (v : 𝕜) : Off env (Function.update env x v) x N :=
  fun _ h _ => Function.update_of_ne h _ _

/-- `e` is defined and has the value `w` whatever `x` and `N` are. -/
def Fixed (I : Interp 𝕜) (P : PowerExt I) (env : String → 𝕜) (x N : String) (e : Expr) (w : 𝕜) :
    Prop := ∀ E, Off env E x N → DefinedF I P E e ∧ evalF I P E e = w

/-- The values of the parts of the rule: `φ = a + k x`, `δ`, and the constant factor `κ`. -/
structure Frame (I : Interp 𝕜) (P : PowerExt I) (env : String → 𝕜) (x N : String)
    (φ δe κe : Expr) (a k δ κ : 𝕜) : Prop where
  k_ne : k ≠ 0
  δ_ne : δ ≠ 0
  arg : ∀ E, Off env E x N → DefinedF I P E φ ∧ evalF I P E φ = a + k * E x
  scale : Fixed I P env x N δe δ
  factor : Fixed I P env x N κe κ

/-- `T` maps neighborhoods of `u` onto neighborhoods. -/
def OpenFnAt (T : 𝕜 → 𝕜) (u : 𝕜) : Prop := 𝓝 (T u) ≤ map T (𝓝 u)

theorem OpenFnAt.of_deriv {T : 𝕜 → 𝕜} {τ u : 𝕜} (h : HasStrictDerivAt T τ u) (h0 : τ ≠ 0) :
    OpenFnAt T u := (h.map_nhds_eq h0).ge

theorem antiderivSubstHoldsF_frame (K : PowerCalc I P) {o : Op1} {T : 𝕜 → 𝕜}
    (hT : ∀ E e, evalF I P E (.app1 o e) = T (evalF I P E e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ a k δ κ : 𝕜,
      Frame I P env x N φ δe κe a k δ κ ∧
      ∀ v, DefinedF I P (Function.update env x v) F → ∃ τ, HasStrictDerivAt T τ (a + k * v) ∧
        OpenFnAt T (a + k * v) ∧ DefinedF I P (Function.update env x v) (.app1 o φ) ∧
        DefinedF I P (Function.update env x (T (a + k * v) * δ⁻¹)) H ∧
        evalF I P (Function.update env x v) F =
          κ * (evalF I P (Function.update env x (T (a + k * v) * δ⁻¹)) H * (τ * (k * δ⁻¹)))) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul κe (.var N)) [(N, H)]
      [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] := by
  intro env hcs t hF
  obtain ⟨a, k, δ, κ, fr, h⟩ := h env hcs
  have hg : ∀ v, evalF I P (Function.update env x v)
      (.app2 .mul (.app1 o φ) (.pow δe (.int (-1)))) = T (a + k * v) * δ⁻¹ := fun v => by
    rw [show evalF I P _ (.app2 .mul (.app1 o φ) (.pow δe (.int (-1)))) =
      evalF I P _ (.app1 o φ) * P.pow (evalF I P _ δe) ((-1 : ℤ) : 𝕜) from rfl, hT,
      (fr.arg _ (.update v)).2, (fr.scale _ (.update v)).2, Int.cast_neg, Int.cast_one,
      K.pow_neg_one, Function.update_self]
  have hat : ∀ v, substAtF I P env [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] x N v =
      T (a + k * v) * δ⁻¹ := fun v => by simpa [substAtF] using hg v
  obtain ⟨τ, hd, ho, -, -, hFt⟩ := h t hF.self_of_nhds
  have hl := hasStrictDerivAt_affine a k t
  have hs : ∀ y : 𝕜, HasStrictDerivAt (fun w => w * δ⁻¹) δ⁻¹ y := fun y => by
    simpa using (hasStrictDerivAt_id y).mul_const δ⁻¹
  have hdg : HasStrictDerivAt (fun v => T (a + k * v) * δ⁻¹) (τ * k * δ⁻¹) t :=
    (hd.comp t hl).mul_const δ⁻¹
  have hopen : 𝓝 (T (a + k * t) * δ⁻¹) ≤ map (fun v => T (a + k * v) * δ⁻¹) (𝓝 t) := by
    rw [← (hs (T (a + k * t))).map_nhds_eq (inv_ne_zero fr.δ_ne),
      show (fun v => T (a + k * v) * δ⁻¹) = (fun w => w * δ⁻¹) ∘ T ∘ fun v => a + k * v from rfl,
      ← map_map, ← map_map, hl.map_nhds_eq fr.k_ne]
    exact map_mono ho
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (N, H) := by simpa using hi
    refine ⟨hF.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : _ = g₁ := by simpa using h₁
      obtain ⟨-, -, -, d, -, -⟩ := h v hv
      refine ⟨d, (fr.scale _ (.update v)).1, trivial, .inl ⟨rfl, -1, by simp [evalF], fun _ => ?_⟩⟩
      rw [(fr.scale _ (.update v)).2]
      exact fr.δ_ne
    · simp only [hat]
      exact hopen (hF.mono fun v hv => (h v hv).choose_spec.2.2.2.1)
  · have hE : ∀ v, Off env (substEnvF I P env [N]
        [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] Φ x v) x N := fun v m h₁ h₂ => by
      simp [substEnvF, h₁, h₂]
    refine ⟨.of_forall fun v => ⟨(fr.factor _ (hE v)).1, trivial⟩, ?_⟩
    have hΦ := hΦ (N, H) (by simp)
    simp only [hat] at hΦ
    have := (hΦ.comp t hdg.hasDerivAt).const_mul κ
    rw [hFt, ← mul_assoc τ]
    refine this.congr_of_eventuallyEq (.of_forall fun v => ?_)
    have hN : substEnvF I P env [N] [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] Φ x v N =
        Φ N (T (a + k * v) * δ⁻¹) := by
      simp only [substEnvF, Function.update_of_ne hNx, List.mem_singleton, ite_true, hat]
    change evalF I P (substEnvF I P env [N] _ Φ x v) κe * substEnvF I P env [N] _ Φ x v N = _
    rw [hN, (fr.factor _ (hE v)).2]
    rfl

/-! ### The parts of a rule -/

/-- `U[T(φ)] = U[δ y]` for `y = T(φ) / δ` and any `U`. -/
theorem Frame.unknown (fr : Frame I P env x N φ δe κe a k δ κ) {o : Op1} {T : 𝕜 → 𝕜}
    (hT : ∀ E e, evalF I P E (.app1 o e) = T (evalF I P E e)) {v : 𝕜}
    (h : DefinedF I P (Function.update env x v) (.fn U (.args [.app1 o φ]))) :
    DefinedF I P (Function.update env x (T (a + k * v) * δ⁻¹))
        (.fn U (.args [.app2 .mul δe (.var x)])) ∧
      evalF I P (Function.update env x (T (a + k * v) * δ⁻¹))
          (.fn U (.args [.app2 .mul δe (.var x)])) =
        evalF I P (Function.update env x v) (.fn U (.args [.app1 o φ])) ∧
      DefinedF I P (Function.update env x v) (.app1 o φ) := by
  have e : evalF I P (Function.update env x (T (a + k * v) * δ⁻¹)) (.app2 .mul δe (.var x)) =
      evalF I P (Function.update env x v) (.app1 o φ) := by
    rw [hT, (fr.arg _ (.update v)).2, show evalF I P _ (.app2 .mul δe (.var x)) = _ * _ from rfl,
      (fr.scale _ (.update _)).2]
    simp only [evalF, Function.update_self]
    rw [mul_comm, inv_mul_cancel_right₀ fr.δ_ne]
  obtain ⟨⟨d, -⟩, hd⟩ := h
  refine ⟨⟨⟨⟨(fr.scale _ (.update _)).1, trivial⟩, trivial⟩, ?_⟩, ?_, d⟩
  · simpa only [Expr.args, evalArgsF, e] using hd
  · simp only [Expr.args, evalF, evalArgsF] at e ⊢
    rw [e]

theorem value_ne_zero {e : Expr} (h : CondF I P env (.ne e (.int 0))) : evalF I P env e ≠ 0 := by
  simpa [evalF] using h.2.2

namespace Fixed

variable {e e₁ e₂ : Expr} {w w₁ w₂ : 𝕜} {m p q r f : String}

theorem var (h₁ : m ≠ x) (h₂ : m ≠ N) : Fixed I P env x N (.var m) (env m) :=
  fun _ h => ⟨trivial, h m h₁ h₂⟩

theorem int (z : ℤ) : Fixed I P env x N (.int z) (z : 𝕜) := fun _ _ => ⟨trivial, rfl⟩

theorem mul (h₁ : Fixed I P env x N e₁ w₁) (h₂ : Fixed I P env x N e₂ w₂) :
    Fixed I P env x N (.app2 .mul e₁ e₂) (w₁ * w₂) := fun E h =>
  ⟨⟨(h₁ E h).1, (h₂ E h).1⟩, congrArg₂ (· * ·) (h₁ E h).2 (h₂ E h).2⟩

theorem inv (K : PowerCalc I P) (h : Fixed I P env x N e w) (h0 : w ≠ 0) :
    Fixed I P env x N (.pow e (.int (-1))) w⁻¹ := fun E hE => by
  refine ⟨⟨(h E hE).1, trivial, .inl ⟨rfl, -1, by simp [evalF], fun _ => ?_⟩⟩, ?_⟩
  · rw [(h E hE).2]
    exact h0
  · simp only [evalF, (h E hE).2, Int.cast_neg, Int.cast_one, K.pow_neg_one]

/-- `w ^ (n - 1)` for an integer `n`. -/
theorem pow_pred (K : PowerCalc I P) (h : Fixed I P env x N e w) (h0 : w ≠ 0) {n : ℤ}
    (h₁ : m ≠ x) (h₂ : m ≠ N) (hn : env m = n) :
    Fixed I P env x N (.pow e (.app2 .add (.var m) (.app2 .mul (.int (-1)) (.int 1))))
      (w ^ (n - 1)) := fun E hE => by
  have e1 : evalF I P E (.app2 .add (.var m) (.app2 .mul (.int (-1)) (.int 1))) =
      ((n - 1 : ℤ) : 𝕜) := by
    simp only [evalF, hE m h₁ h₂, hn]
    push_cast
    ring
  refine ⟨⟨(h E hE).1, ⟨trivial, trivial, trivial⟩, .inr ?_⟩, ?_⟩
  · rw [(h E hE).2, e1]
    exact K.int_defined _ _ h0
  · rw [show evalF I P E (.pow e (.app2 .add (.var m) (.app2 .mul (.int (-1)) (.int 1)))) =
      P.pow (evalF I P E e) (evalF I P E (.app2 .add (.var m) (.app2 .mul (.int (-1)) (.int 1))))
      from rfl, (h E hE).2, e1, K.pow_int]

/-- A function of two parameters. -/
theorem fn_two (h : DefinedF I P env (.fn f (.args [.var p, .var q])))
    (hp : p ≠ x ∧ p ≠ N) (hq : q ≠ x ∧ q ≠ N) :
    Fixed I P env x N (.fn f (.args [.var p, .var q]))
      (evalF I P env (.fn f (.args [.var p, .var q]))) := fun E hE => by
  simpa only [Expr.args, DefinedF, DefinedArgsF, evalF, evalArgsF, hE p hp.1 hp.2, hE q hq.1 hq.2,
    and_true] using h

/-- A function of three parameters. -/
theorem fn_three (h : DefinedF I P env (.fn f (.args [.var p, .var q, .var r])))
    (hp : p ≠ x ∧ p ≠ N) (hq : q ≠ x ∧ q ≠ N) (hr : r ≠ x ∧ r ≠ N) :
    Fixed I P env x N (.fn f (.args [.var p, .var q, .var r]))
      (evalF I P env (.fn f (.args [.var p, .var q, .var r]))) := fun E hE => by
  simpa only [Expr.args, DefinedF, DefinedArgsF, evalF, evalArgsF, hE p hp.1 hp.2, hE q hq.1 hq.2,
    hE r hr.1 hr.2, and_true] using h

end Fixed

/-- `φ = e + f x`. -/
theorem Frame.affine {e f : String} (he : e ≠ x ∧ e ≠ N) (hf : f ≠ x ∧ f ≠ N) (h0 : env f ≠ 0)
    (hδ : δ ≠ 0) (s : Fixed I P env x N δe δ) (c : Fixed I P env x N κe κ) :
    Frame I P env x N (.app2 .add (.var e) (.app2 .mul (.var f) (.var x))) δe κe (env e) (env f)
      δ κ :=
  ⟨h0, hδ, fun E h => ⟨⟨trivial, trivial, trivial⟩, by
    simp only [evalF, h e he.1 he.2, h f hf.1 hf.2]⟩, s, c⟩

/-- `φ = c (a + b x)`. -/
theorem Frame.scaled {c a b : String} (hc : c ≠ x ∧ c ≠ N) (ha : a ≠ x ∧ a ≠ N)
    (hb : b ≠ x ∧ b ≠ N) (hc0 : env c ≠ 0) (hb0 : env b ≠ 0) (hδ : δ ≠ 0)
    (s : Fixed I P env x N δe δ) (f : Fixed I P env x N κe κ) :
    Frame I P env x N (.app2 .mul (.var c) (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))))
      δe κe (env c * env a) (env c * env b) δ κ :=
  ⟨mul_ne_zero hc0 hb0, hδ, fun E h => ⟨⟨trivial, trivial, trivial, trivial⟩, by
    simp only [evalF, h c hc.1 hc.2, h a ha.1 ha.2, h b hb.1 hb.2]
    ring⟩, s, f⟩

/-- `φ = (e + f x) / 2`. -/
theorem Frame.half (K : PowerCalc I P) {e f : String} (he : e ≠ x ∧ e ≠ N) (hf : f ≠ x ∧ f ≠ N)
    (h0 : env f ≠ 0) (hδ : δ ≠ 0) (s : Fixed I P env x N δe δ) (c : Fixed I P env x N κe κ) :
    Frame I P env x N (.app2 .mul (.app2 .add (.var e) (.app2 .mul (.var f) (.var x)))
      (.pow (.int 2) (.int (-1)))) δe κe (env e * 2⁻¹) (env f * 2⁻¹) δ κ :=
  ⟨mul_ne_zero h0 (by simp), hδ, fun E h =>
    ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial, .inl ⟨rfl, -1, by simp [evalF], by
      simp [evalF]⟩⟩, by
      simp only [evalF, h e he.1 he.2, h f hf.1 hf.2, Int.cast_neg, Int.cast_one, K.pow_neg_one,
        Int.cast_ofNat]
      ring⟩, s, c⟩

/-! ### An unknown function of `T(φ)` -/

/-- The factor `W` of `F` and the factor `Q` of `H` agree: `W = κ Q dy/dx`. -/
def Step (I : Interp 𝕜) (P : PowerExt I) (env : String → 𝕜) (x : String) (φ : Expr) (o : Op1)
    (T : 𝕜 → 𝕜) (a k δ κ : 𝕜) (W Q : Expr) : Prop :=
  ∀ v, DefinedF I P (Function.update env x v) (.app1 o φ) →
    DefinedF I P (Function.update env x v) W → ∃ τ, HasStrictDerivAt T τ (a + k * v) ∧
      OpenFnAt T (a + k * v) ∧
      DefinedF I P (Function.update env x (T (a + k * v) * δ⁻¹)) Q ∧
      evalF I P (Function.update env x v) W =
        κ * (evalF I P (Function.update env x (T (a + k * v) * δ⁻¹)) Q * (τ * (k * δ⁻¹)))

section Unknown

variable {o : Op1} {T : 𝕜 → 𝕜} {W Q : Expr}

/-- `∫ U[T(φ)] W dx = κ · (∫ Q U[δ y] dy)[y = T(φ) / δ]`. -/
theorem antiderivSubstHoldsF_unknown (K : PowerCalc I P)
    (hT : ∀ E e, evalF I P E (.app1 o e) = T (evalF I P E e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ a k δ κ : 𝕜,
      Frame I P env x N φ δe κe a k δ κ ∧ Step I P env x φ o T a k δ κ W Q) :
    AntiderivSubstHoldsF I P x cs (.app2 .mul (.fn U (.args [.app1 o φ])) W)
      (.app2 .mul κe (.var N))
      [(N, .app2 .mul Q (.fn U (.args [.app2 .mul δe (.var x)])))]
      [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] :=
  antiderivSubstHoldsF_frame K hT hNx fun env hcs => by
    obtain ⟨a, k, δ, κ, fr, st⟩ := h env hcs
    refine ⟨a, k, δ, κ, fr, fun v hv => ?_⟩
    obtain ⟨d, e, dT⟩ := fr.unknown hT hv.1
    obtain ⟨τ, h₁, h₂, dQ, e₂⟩ := st v dT hv.2
    refine ⟨τ, h₁, h₂, dT, ⟨dQ, d⟩, ?_⟩
    rw [show evalF I P _ (.app2 .mul _ W) = _ * evalF I P _ W from rfl,
      show evalF I P _ (.app2 .mul Q _) = evalF I P _ Q * _ from rfl, e, e₂]
    ring

/-- `∫ U[T(φ)] W dx = κ · (∫ U[δ y] dy)[y = T(φ) / δ]`. -/
theorem antiderivSubstHoldsF_unknown_one (K : PowerCalc I P)
    (hT : ∀ E e, evalF I P E (.app1 o e) = T (evalF I P E e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ a k δ κ : 𝕜,
      Frame I P env x N φ δe κe a k δ κ ∧ Step I P env x φ o T a k δ κ W (.int 1)) :
    AntiderivSubstHoldsF I P x cs (.app2 .mul (.fn U (.args [.app1 o φ])) W)
      (.app2 .mul κe (.var N)) [(N, .fn U (.args [.app2 .mul δe (.var x)]))]
      [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] :=
  antiderivSubstHoldsF_frame K hT hNx fun env hcs => by
    obtain ⟨a, k, δ, κ, fr, st⟩ := h env hcs
    refine ⟨a, k, δ, κ, fr, fun v hv => ?_⟩
    obtain ⟨d, e, dT⟩ := fr.unknown hT hv.1
    obtain ⟨τ, h₁, h₂, -, e₂⟩ := st v dT hv.2
    refine ⟨τ, h₁, h₂, dT, d, ?_⟩
    rw [show evalF I P _ (.app2 .mul _ W) = _ * evalF I P _ W from rfl, e, e₂,
      show evalF I P _ (.int 1) = ((1 : ℤ) : 𝕜) from rfl, Int.cast_one]
    ring

/-- `∫ U[T(φ)] dx = κ · (∫ Q U[δ y] dy)[y = T(φ) / δ]`. -/
theorem antiderivSubstHoldsF_unknown_alone (K : PowerCalc I P)
    (hT : ∀ E e, evalF I P E (.app1 o e) = T (evalF I P E e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ a k δ κ : 𝕜,
      Frame I P env x N φ δe κe a k δ κ ∧ Step I P env x φ o T a k δ κ (.int 1) Q) :
    AntiderivSubstHoldsF I P x cs (.fn U (.args [.app1 o φ])) (.app2 .mul κe (.var N))
      [(N, .app2 .mul Q (.fn U (.args [.app2 .mul δe (.var x)])))]
      [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] :=
  antiderivSubstHoldsF_frame K hT hNx fun env hcs => by
    obtain ⟨a, k, δ, κ, fr, st⟩ := h env hcs
    refine ⟨a, k, δ, κ, fr, fun v hv => ?_⟩
    obtain ⟨d, e, dT⟩ := fr.unknown hT hv
    obtain ⟨τ, h₁, h₂, dQ, e₂⟩ := st v dT trivial
    refine ⟨τ, h₁, h₂, dT, ⟨dQ, d⟩, ?_⟩
    rw [show evalF I P _ (.int 1) = ((1 : ℤ) : 𝕜) from rfl, Int.cast_one] at e₂
    rw [show evalF I P _ (.app2 .mul Q _) = evalF I P _ Q * _ from rfl, e]
    linear_combination evalF I P (Function.update env x v) (.fn U (.args [.app1 o φ])) * e₂

end Unknown

/-! ### The functions -/

/-- `T' = σ C` and `C² = α + β T²`. -/
structure FirstOrder (T C : 𝕜 → 𝕜) (σ α β : 𝕜) : Prop where
  deriv : ∀ u, HasStrictDerivAt T (σ * C u) u
  σ_ne : σ ≠ 0
  sq : ∀ u, C u ^ 2 = α + β * T u ^ 2

/-- `T' = σ (1 + ρ T²)`, which is not `0`, where `D` holds. -/
structure SecondOrder (T : 𝕜 → 𝕜) (D : 𝕜 → Prop) (σ ρ : 𝕜) : Prop where
  deriv : ∀ u, D u → HasStrictDerivAt T (σ * (1 + ρ * T u ^ 2)) u
  ne : ∀ u, D u → σ * (1 + ρ * T u ^ 2) ≠ 0

theorem FirstOrder.open_of_ne {T C : 𝕜 → 𝕜} {σ α β u : 𝕜} (S : FirstOrder T C σ α β)
    (h : C u ≠ 0) : OpenFnAt T u := .of_deriv (S.deriv u) (mul_ne_zero S.σ_ne h)

theorem SecondOrder.open_of {T : 𝕜 → 𝕜} {D : 𝕜 → Prop} {σ ρ u : 𝕜} (S : SecondOrder T D σ ρ)
    (h : D u) : OpenFnAt T u := .of_deriv (S.deriv u h) (S.ne u h)

/-- Over ℂ, a function with derivatives everywhere is an open map if its derivative has no zero in
a punctured neighborhood of a point. -/
theorem OpenFnAt.complex {T T' : ℂ → ℂ} {u T'' : ℂ} (h : ∀ w, HasDerivAt T (T' w) w)
    (h' : HasDerivAt T' T'' u) (h0 : T' u = 0 → T'' ≠ 0) : OpenFnAt T u := by
  have ha : AnalyticAt ℂ T u :=
    (Differentiable.analyticAt (fun w => (h w).differentiableAt) u)
  refine ha.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_
  have hz : ∀ᶠ w in 𝓝 u, T' w = 0 := by
    filter_upwards [hc.eventually_nhds] with w hw
    exact ((h w).congr_of_eventuallyEq (hw.mono fun _ e => e.symm)).unique (hasDerivAt_const w _)
  exact h0 hz.self_of_nhds ((h'.congr_of_eventuallyEq (hz.mono fun _ e => e.symm)).unique
    (hasDerivAt_const u 0))

end OSR.FractionalPower
