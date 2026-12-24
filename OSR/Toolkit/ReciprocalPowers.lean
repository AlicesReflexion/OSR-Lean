module

public import OSR.Toolkit.InverseTangentSubstitution
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-! # The substitution `y = 1/x` in products of powers

`Laws.reciprocal_power` has the factor `y^(m + 2)` that the powers of `x` leave in the denominator of the new integrand. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `(1/t)^(m + 2) = 1/(t^m t²)`, and `t^m (1/t)^m = 1`. -/
theorem Laws.reciprocal_power (L : Laws I P) (J : PowerIdentities I P) {t m : 𝕜} (h : P.powDefined t m) :
    (P.powDefined t⁻¹ (m + 2) ∧ P.pow t⁻¹ (m + 2) = (P.pow t m)⁻¹ * (t ^ 2)⁻¹) ∧
      P.powDefined t⁻¹ m ∧ P.pow t m * P.pow t⁻¹ m = 1 := by
  have t0 := L.pow.ne_zero _ _ h
  obtain ⟨h1, h2⟩ := J.inv _ _ (L.dom_neg h)
  rw [neg_neg, L.pow_neg h] at h2
  rw [neg_neg] at h1
  have h3 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have h4 := L.pow.pow_int t⁻¹ 2
  push_cast at h3 h4
  obtain ⟨h5, h6⟩ := L.alg.add _ _ _ h1 h3
  refine ⟨⟨h5, ?_⟩, h1, ?_⟩
  · rw [h6, h2, h4]
    simp
  · rw [h2, mul_inv_cancel₀ (L.pow_ne h)]

/-- `Laws.subst_one` with the value `z` of the new antiderivative in place of the environment of the substitution. -/
theorem Laws.subst_value (L : Laws I P) {x n : String} {cs : List Cond} {F G H g : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∃ (c : 𝕜) (y : 𝕜 → 𝕜),
      (∀ v, val I P (Function.update env x v) g = y v) ∧ ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F) → ∃ g' : 𝕜,
        Dom I P (Function.update env x t) g ∧ HasStrictDerivAt y g' t ∧ g' ≠ 0 ∧
        Dom I P (Function.update env x (y t)) H ∧
        val I P (Function.update env x t) F = c * (val I P (Function.update env x (y t)) H * g') ∧
        ∀ z : 𝕜, Dom I P (Function.update (Function.update env n z) x t) G ∧
          val I P (Function.update (Function.update env n z) x t) G = c * z) :
    AntiderivSubstHoldsF I P x cs F G [(n, H)] [(n, g)] := by
  refine L.subst_one fun env hc => ?_
  obtain ⟨c, y, hy, h⟩ := h env hc
  refine ⟨c, y, hy, fun t hF => ?_⟩
  obtain ⟨g', h1, h2, h3, h4, h5, h6⟩ := h t hF
  refine ⟨g', h1, h2, h3, h4, h5, fun Φ => ?_⟩
  have e : substEnvF I P env [n] [(n, g)] Φ x t = Function.update (Function.update env n (Φ n (y t))) x t := by
    unfold substEnvF
    congr 1
    funext k
    by_cases hk : k = n
    · subst hk
      simp [substAtF, (L.read _ _).1, hy]
    · simp [hk]
  rw [e]
  exact h6 _

/-- **The substitution `y = 1/x`**: `∫ F dx = -c (∫ H dy)[y = 1/x]` for `F(x) = c H(1/x)/x²`, with a constant `c`. -/
theorem Laws.subst_reciprocal (L : Laws I P) {x n : String} {cs : List Cond} {F G H : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∃ c : 𝕜, ∀ t : 𝕜, Dom I P (Function.update env x t) F →
      t ≠ 0 ∧ Dom I P (Function.update env x t⁻¹) H ∧
        val I P (Function.update env x t) F = c * (val I P (Function.update env x t⁻¹) H * (t ^ 2)⁻¹) ∧
        ∀ z : 𝕜, Dom I P (Function.update (Function.update env n z) x t) G ∧
          val I P (Function.update (Function.update env n z) x t) G = -c * z) :
    AntiderivSubstHoldsF I P x cs F G [(n, H)] [(n, .app2 .mul (.int 1) (.pow (.var x) (.int (-1))))] := by
  refine L.subst_value fun env hc => ?_
  obtain ⟨c, h⟩ := h env hc
  refine ⟨-c, fun v => v⁻¹, fun v => by simp [val], fun t hF => ?_⟩
  obtain ⟨t0, h1, h2, h3⟩ := h t hF.self_of_nhds
  exact ⟨-(t ^ 2)⁻¹, by simp [Dom, val, t0], hasStrictDerivAt_inv t0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)),
    h1, by rw [h2]; ring, h3⟩

end OSR.Toolkit
