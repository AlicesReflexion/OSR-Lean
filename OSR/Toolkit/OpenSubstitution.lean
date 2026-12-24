module

public import OSR.Toolkit.LocalFactor

@[expose] public section

/-!
# Substitutions at a point where the derivative of the inner function is zero

`antiderivSubstHoldsF_open` is for a rule such as `∫ x f(x ^ 2) dx`, where `x ^ 2` maps a
neighborhood of `0` to one side of `0` only: the integral on the right has to be defined near the
image of the point.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x N : String} {cs : List Cond}
  {F H g κe : Expr}

/-- `∫ F dx = C (∫ H dy)[y = g]` with a constant `C`, if `H` is defined near `g`. -/
theorem antiderivSubstHoldsF_open (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ (C : 𝕜) (y : 𝕜 → 𝕜), ∀ v : 𝕜,
      DefinedF I P (Function.update env x v) F →
        (DefinedF I P (Function.update env x v) g ∧ evalF I P (Function.update env x v) g = y v) ∧
        (∀ E, Off env E x N → E x = v → DefinedF I P E κe ∧ evalF I P E κe = C) ∧
        (∀ᶠ u in 𝓝 (y v), DefinedF I P (Function.update env x u) H) ∧
        ∃ y', HasDerivAt y y' v ∧ evalF I P (Function.update env x v) F =
          C * (evalF I P (Function.update env x (y v)) H * y')) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF
  obtain ⟨C, y, h⟩ := h env hcs
  have h := hF.mono h
  obtain ⟨-, -, hH, y', hy, hFt⟩ := h.self_of_nhds
  have hat : ∀ᶠ v in 𝓝 t, substAtF I P env [(N, g)] x N v = y v := h.mono fun v hv => by
    simpa [substAtF] using hv.1.2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (N, H) := by simpa using hi
    refine ⟨h.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact hv.1.1
    · rw [hat.self_of_nhds]
      exact hH
  · have hE : ∀ v, Off env (substEnvF I P env [N] [(N, g)] Φ x v) x N := fun v m h₁ h₂ => by
      simp [substEnvF, h₁, h₂]
    have hx : ∀ v, substEnvF I P env [N] [(N, g)] Φ x v x = v := fun v => by simp [substEnvF]
    refine ⟨h.mono fun v hv => ⟨(hv.2.1 _ (hE v) (hx v)).1, trivial⟩, ?_⟩
    have hΦ := hΦ (N, H) (by simp)
    rw [hat.self_of_nhds] at hΦ
    have := (hΦ.comp t hy).const_mul C
    rw [hFt]
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [h, hat] with v hv hv'
    have hN' : substEnvF I P env [N] [(N, g)] Φ x v N = Φ N (y v) := by
      simp only [substEnvF, Function.update_of_ne hN, List.mem_singleton, ite_true, hv']
    change evalF I P (substEnvF I P env [N] _ Φ x v) κe * substEnvF I P env [N] _ Φ x v N = _
    rw [hN', (hv.2.1 _ (hE v) (hx v)).2]
    rfl

end OSR.FractionalPower
