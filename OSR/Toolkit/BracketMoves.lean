module

public import OSR.HeadSemantics

@[expose] public section

/-!
# Rules that only move brackets

Some of Rubi's rules return the integral of the same integrand: they write `F[c x + d]` for
`F[v]` with a linear `v`, or `a (b c)` for `(a b) c`.  Their statements say that the integral of the
rewritten integrand is an antiderivative of the integrand.  This holds in every interpretation.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `∫ F = ∫ H` if `H` is defined where `F` is, with the same value. -/
theorem same_integral {cs : List Cond} {F H : Expr} {n : String} (hn : n ≠ "x")
    (h : ∀ env : String → 𝕜, DefinedF I P env F →
      DefinedF I P env H ∧ evalF I P env H = evalF I P env F) :
    AntiderivRecHoldsF I P "x" cs F (.var n) [(n, H)] := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · rw [List.mem_singleton.1 hi]
    exact hF.mono fun v hv => (h _ hv).1
  · have hd := hΦ _ (List.mem_singleton.2 rfl)
    rw [(h _ hF.self_of_nhds).2] at hd
    refine ⟨.of_forall fun v => by simp [DefinedF], ?_⟩
    simpa [evalF, recEnv, Function.update_of_ne hn] using hd

/-- `∫ (A B) C = ∫ A (B C)`. -/
theorem mul_assoc_integral {cs : List Cond} {A B C : Expr} {n : String} (hn : n ≠ "x") :
    AntiderivRecHoldsF I P "x" cs (.app2 .mul (.app2 .mul A B) C) (.var n)
      [(n, .app2 .mul A (.app2 .mul B C))] :=
  same_integral hn fun env h => by
    simp only [DefinedF, evalF] at h ⊢
    exact ⟨by tauto, (mul_assoc _ _ _).symm⟩

end OSR.Toolkit
