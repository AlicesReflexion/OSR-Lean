module

public import OSR.Toolkit.MonomialCarry

@[expose] public section

/-!
# Substitutions with a factor that is constant only near each point

Rubi writes `∫ F dx = κ(x) (∫ H dy)[y = g(x)]`, where `κ` is a product such as
`cos w / (√(1 + sin w) √(1 - sin w))`: over ℝ it is `1` or `-1`, and it changes sign only where
`cos w = 0`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x N : String} {cs : List Cond}
  {F H g κe : Expr}

/-- `∫ F dx = κ (∫ H dy)[y = g]`, if `κ` is constant near each point where `F` is defined, and
`F = κ H(g) g'` there. -/
theorem antiderivSubstHoldsF_local (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ κ y : 𝕜 → 𝕜, ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
      (∀ᶠ v in 𝓝 t, κ v = κ t) ∧ ∀ᶠ v in 𝓝 t,
        (DefinedF I P (Function.update env x v) g ∧ evalF I P (Function.update env x v) g = y v) ∧
        (∀ E, Off env E x N → E x = v → DefinedF I P E κe ∧ evalF I P E κe = κ v) ∧
        DefinedF I P (Function.update env x (y v)) H ∧
        ∃ y', HasStrictDerivAt y y' v ∧ y' ≠ 0 ∧ evalF I P (Function.update env x v) F =
          κ v * (evalF I P (Function.update env x (y v)) H * y')) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF
  obtain ⟨κ, y, h⟩ := h env hcs
  obtain ⟨hκ, h⟩ := h t hF
  obtain ⟨⟨-, hg⟩, -, -, y', hy, h0, hFt⟩ := h.self_of_nhds
  have hat : ∀ᶠ v in 𝓝 t, substAtF I P env [(N, g)] x N v = y v := h.mono fun v hv => by
    simpa [substAtF] using hv.1.2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (N, H) := by simpa using hi
    refine ⟨h.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact hv.1.1
    · rw [hat.self_of_nhds, ← hy.map_nhds_eq h0]
      exact h.mono fun v hv => hv.2.2.1
  · have hE : ∀ v, Off env (substEnvF I P env [N] [(N, g)] Φ x v) x N := fun v m h₁ h₂ => by
      simp [substEnvF, h₁, h₂]
    have hx : ∀ v, substEnvF I P env [N] [(N, g)] Φ x v x = v := fun v => by simp [substEnvF]
    refine ⟨h.mono fun v hv => ⟨(hv.2.1 _ (hE v) (hx v)).1, trivial⟩, ?_⟩
    have hΦ := hΦ (N, H) (by simp)
    rw [hat.self_of_nhds] at hΦ
    have := (hΦ.comp t hy.hasDerivAt).const_mul (κ t)
    rw [hFt]
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [h, hat, hκ] with v hv hv' hv''
    have hN' : substEnvF I P env [N] [(N, g)] Φ x v N = Φ N (y v) := by
      simp only [substEnvF, Function.update_of_ne hN, List.mem_singleton, ite_true, hv']
    change evalF I P (substEnvF I P env [N] _ Φ x v) κe * substEnvF I P env [N] _ Φ x v N = _
    rw [hN', (hv.2.1 _ (hE v) (hx v)).2, hv'']
    rfl

/-- `S q` is constant near `t` if `S` is continuous and not `0`, `q > 0`, and `(S q)²` is
constant. -/
theorem eventually_const_of_sq {S q κ : ℝ → ℝ} {M t : ℝ} (hS : ContinuousAt S t)
    (h : ∀ᶠ v in 𝓝 t, κ v = S v * q v ∧ S v ≠ 0 ∧ 0 < q v ∧ κ v ^ 2 = M) :
    ∀ᶠ v in 𝓝 t, κ v = κ t := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.self_of_nhds
  rcases lt_or_gt_of_ne h₂ with h₂ | h₂
  · filter_upwards [h, hS.eventually_lt_const h₂] with v ⟨h₅, _, h₆, h₇⟩ h₈
    have := mul_neg_of_neg_of_pos h₈ h₆
    have := mul_neg_of_neg_of_pos h₂ h₃
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h₇.trans h₄.symm) with h | h <;> linarith
  · filter_upwards [h, hS.eventually_const_lt h₂] with v ⟨h₅, _, h₆, h₇⟩ h₈
    have := mul_pos h₈ h₆
    have := mul_pos h₂ h₃
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h₇.trans h₄.symm) with h | h <;> linarith

end OSR.FractionalPower
