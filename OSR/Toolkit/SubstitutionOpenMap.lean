module

public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Substitutions with an open map

If `y` is differentiable near `t` and `y'(t) ≠ 0`, then `y` takes every value near `y(t)`.  So the new integrand
`H`, which may have unknown functions, has values near `y(t)` if `H(y(v))` has values for `v` near `t`. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A rule `∫ F dx = c (∫ H dy)[y = g(x)]` for a function `y` with `y' ≠ 0`. -/
theorem Laws.subst_openMap (L : Laws I P) (hM : OpenMaps 𝕜) {n : String} {cs : List Cond} {F G H g : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∃ (y y' : 𝕜 → 𝕜) (c : 𝕜),
      (∀ v, val I P (Function.update env "x" v) g = y v) ∧
      ∀ v, Dom I P (Function.update env "x" v) F →
        HasDerivAt y (y' v) v ∧ y' v ≠ 0 ∧ Dom I P (Function.update env "x" v) g ∧
        Dom I P (Function.update env "x" (y v)) H ∧
        val I P (Function.update env "x" v) F = c * (val I P (Function.update env "x" (y v)) H * y' v) ∧
        ∀ z, Dom I P (Function.update (fun k => if k = n then z else env k) "x" v) G ∧
          val I P (Function.update (fun k => if k = n then z else env k) "x" v) G = c * z) :
    AntiderivSubstHoldsF I P "x" cs F G [(n, H)] [(n, g)] := by
  refine L.subst_near fun env hc t hF => ?_
  obtain ⟨y, y', c, hy, h⟩ := h env hc
  have h1 := hF.mono h
  have h0 := h1.self_of_nhds
  refine ⟨y, y' t, c, h0.1, h1.mono fun v hv => hv.2.2.1, hy, ?_, h0.2.2.2.2.1, h1.mono fun v hv Φ => ?_⟩
  · exact hM y _ t (h1.mono fun v hv => hv.1.differentiableAt) h0.1 h0.2.1
      (mem_map.2 (h1.mono fun v hv => hv.2.2.2.1))
  · have e : (fun k => if k ∈ [n] then Φ k (y v) else env k) = fun k => if k = n then Φ n (y v) else env k := by
      funext k
      by_cases hk : k = n <;> simp [hk]
    rw [e]
    exact hv.2.2.2.2.2 _

end

end OSR.Toolkit
