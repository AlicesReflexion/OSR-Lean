module

public import OSR.Toolkit.BasePowers

@[expose] public section

/-!
# Results with a locally constant weight

Some rules take a factor such as `(b u) ^ n / u ^ n` out of an integral.  It depends on `x`, but its
derivative is zero.  `antiderivRecHoldsF_weight` proves `∫ F dx = K · ∫ H dx` for such a weight `K`,
and `antiderivRecHoldsF_weight₂` proves `∫ F dx = C · ∫ H₁ dx + K · ∫ H₂ dx` with a constant `C`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem recEnv_agree {env : String → 𝕜} {holes : List String} {Φ : String → 𝕜 → 𝕜} {v : 𝕜}
    {K : Expr} (hK : ∀ n ∈ holes, n ∉ K.varList) :
    ∀ m ∈ K.varList, recEnv env holes Φ "x" v m = Function.update env "x" v m := by
  intro m hm
  have h : m ∉ holes := fun h => hK m h hm
  by_cases hx : m = "x"
  · subst hx; simp [recEnv]
  · simp [recEnv, Function.update_of_ne hx, h]

/-- `∫ F dx = K · ∫ H dx`, where the weight `K` has the derivative zero. -/
theorem antiderivRecHoldsF_weight {cs : List Cond} {F K H : Expr} {n : String}
    (hn : n ≠ "x") (hK : n ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ v : 𝕜,
      DefinedF I P (Function.update env "x" v) F →
        DefinedF I P (Function.update env "x" v) K ∧ DefinedF I P (Function.update env "x" v) H ∧
        evalF I P (Function.update env "x" v) F =
          evalF I P (Function.update env "x" v) K * evalF I P (Function.update env "x" v) H ∧
        HasDerivAt (fun w => evalF I P (Function.update env "x" w) K) 0 v) :
    AntiderivRecHoldsF I P "x" cs F (.app2 .mul K (.var n)) [(n, H)] := by
  intro env hc t hF
  have hK' : ∀ m ∈ [n], m ∉ K.varList := by simpa using hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hF.mono fun v hv => ⟨?_, trivial⟩, ?_⟩⟩
  · obtain rfl : i = (n, H) := by simpa using hi
    exact hF.mono fun v hv => (h env hc v hv).2.1
  · exact (definedF_congr I P K (recEnv_agree hK')).2 (h env hc v hv).1
  · obtain ⟨-, -, e, d⟩ := h env hc t hF.self_of_nhds
    have h1 := d.fun_mul (hΦ (n, H) (by simp))
    rw [zero_mul, zero_add, ← e] at h1
    refine h1.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [evalF, List.map_cons, List.map_nil]
    rw [evalF_congr I P K (recEnv_agree hK')]
    simp [recEnv, Function.update_of_ne hn]

/-- `∫ F dx = C · ∫ H₁ dx + K · ∫ H₂ dx`, where the weights `C` and `K` have the derivative zero. -/
theorem antiderivRecHoldsF_weight₂ {cs : List Cond} {F C K H₁ H₂ : Expr} {n₁ n₂ : String}
    (hn₁ : n₁ ≠ "x") (hn₂ : n₂ ≠ "x") (hC : ∀ n ∈ [n₁, n₂], n ∉ C.varList)
    (hK : ∀ n ∈ [n₁, n₂], n ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ v : 𝕜,
      DefinedF I P (Function.update env "x" v) F →
        (DefinedF I P (Function.update env "x" v) C ∧ DefinedF I P (Function.update env "x" v) K ∧
          DefinedF I P (Function.update env "x" v) H₁ ∧
          DefinedF I P (Function.update env "x" v) H₂) ∧
        evalF I P (Function.update env "x" v) F =
          evalF I P (Function.update env "x" v) C * evalF I P (Function.update env "x" v) H₁ +
          evalF I P (Function.update env "x" v) K * evalF I P (Function.update env "x" v) H₂ ∧
        HasDerivAt (fun w => evalF I P (Function.update env "x" w) C) 0 v ∧
        HasDerivAt (fun w => evalF I P (Function.update env "x" w) K) 0 v) :
    AntiderivRecHoldsF I P "x" cs F
      (.app2 .add (.app2 .mul C (.var n₁)) (.app2 .mul K (.var n₂))) [(n₁, H₁), (n₂, H₂)] := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ =>
    ⟨hF.mono fun v hv => ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩⟩, ?_⟩⟩
  · have hi : i = (n₁, H₁) ∨ i = (n₂, H₂) := by simpa using hi
    rcases hi with rfl | rfl
    · exact hF.mono fun v hv => (h env hc v hv).1.2.2.1
    · exact hF.mono fun v hv => (h env hc v hv).1.2.2.2
  · exact (definedF_congr I P C (recEnv_agree hC)).2 (h env hc v hv).1.1
  · exact (definedF_congr I P K (recEnv_agree hK)).2 (h env hc v hv).1.2.1
  · obtain ⟨-, e, d₁, d₂⟩ := h env hc t hF.self_of_nhds
    have h1 := (d₁.fun_mul (hΦ (n₁, H₁) (by simp))).fun_add (d₂.fun_mul (hΦ (n₂, H₂) (by simp)))
    rw [zero_mul, zero_mul, zero_add, zero_add, ← e] at h1
    refine h1.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [evalF, List.map_cons, List.map_nil]
    rw [evalF_congr I P C (recEnv_agree hC), evalF_congr I P K (recEnv_agree hK)]
    simp [recEnv, Function.update_of_ne hn₁, Function.update_of_ne hn₂]

/-- `(b u) ^ p / u ^ p` has the derivative zero. -/
theorem Unscale.weight (U : Unscale I P) (K : PowerCalc I P) (A : PowerAlg I P) {b p t : 𝕜}
    {f : 𝕜 → 𝕜} (hb : (∃ k : ℤ, p = k) ∨ I.lt 0 b) (hf : ContinuousAt f t)
    (h : P.powDefined (b * f t) p) :
    HasDerivAt (fun w => P.pow (b * f w) p * (P.pow (f w) p)⁻¹) 0 t := by
  refine (hasDerivAt_const t (P.pow b p)).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun w => b * f w) t := continuousAt_const.mul hf
  filter_upwards [hc.eventually (K.defined_nhds _ _ h)] with w hw
  obtain ⟨h1, h2⟩ := U.split A hb hw
  rw [h2, mul_inv_cancel_right₀ (A.ne_zero _ _ h1)]

/-- `(d x ^ q) ^ m / x ^ (m q)` has the derivative zero. -/
theorem nested_weight (L : Laws I P) {d q m t : 𝕜} (h1 : P.powDefined t q)
    (h2 : P.powDefined (d * P.pow t q) m) (h3 : P.powDefined t (m * q)) :
    HasDerivAt (fun w => P.pow (d * P.pow w q) m * (P.pow w (m * q))⁻¹) 0 t := by
  have h0 := L.pow.ne_zero _ _ h1
  have ha := L.pow.ne_zero _ _ h2
  have hb := L.alg.ne_zero _ _ h3
  have d1 := L.deriv_pow ((L.deriv_pow (hasDerivAt_id' t) (.inr h1)).const_mul d) (.inr h2)
  have d2 := (L.deriv_pow (hasDerivAt_id' t) (.inr h3)).fun_inv hb
  refine (d1.fun_mul d2).congr_deriv ?_
  rw [L.pow.pow_eq (p := m) (q := m + -1) (-1) ha (by push_cast; rfl),
    L.pow.pow_eq (p := q) (q := q + -1) (-1) h0 (by push_cast; rfl),
    L.pow.pow_eq (p := m * q) (q := m * q + -1) (-1) h0 (by push_cast; rfl)]
  simp only [zpow_neg_one]
  generalize P.pow (d * P.pow t q) m = A
  generalize P.pow t (m * q) = B at hb ⊢
  generalize P.pow t q = Q at ha ⊢
  have hd := left_ne_zero_of_mul ha
  have hQ := right_ne_zero_of_mul ha
  field_simp
  ring

end OSR.Toolkit
