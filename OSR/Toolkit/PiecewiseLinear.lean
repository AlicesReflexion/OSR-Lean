module

public import OSR.Heads.Comparison
public import OSR.Toolkit.InverseTangentSubstitution
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.ReductionDerivative

@[expose] public section

/-! # Rules for piecewise linear functions

A function `u` that satisfies `osr1#piecewiseLinear` has one derivative `a ≠ 0` wherever it is
defined nearby (`PiecewiseLinear.reads`), so for two of them `b u - a v` is locally constant
(`PiecewiseLinear.apart`).  `Laws.rec_near` proves a rule `∫ F = A + c ∫ H` from the derivative of
`A` at a point. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem Laws.rec_near (L : Laws I P) {x n : String} {cs : List Cond} {F G H : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F) → ∃ (A : 𝕜 → 𝕜) (A' c : 𝕜),
        HasDerivAt A A' t ∧
        val I P (Function.update env x t) F = A' + c * val I P (Function.update env x t) H ∧
        ∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) H ∧ ∀ Φ : String → 𝕜 → 𝕜,
          Dom I P (recEnv env [n] Φ x v) G ∧
          val I P (recEnv env [n] Φ x v) G = A v + c * Φ n v) :
    AntiderivRecHoldsF I P x cs F G [(n, H)] := by
  intro env hc t hF
  obtain ⟨A, A', c, hA, e, hG⟩ := h env (L.conds hc) t (hF.mono fun v hv => (L.read _ _).2.1 hv)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hG.mono fun v hv => (L.read _ _).2.2 (hv.2 Φ).1, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hG.mono fun v hv => (L.read _ _).2.2 hv.1
  · have h1 := hA.add ((hΦ (n, H) (by simp)).const_mul c)
    rw [(L.read _ H).1, ← e, ← (L.read _ F).1] at h1
    exact h1.congr_of_eventuallyEq (hG.mono fun v hv => (L.read _ _).1.trans (hv.2 Φ).2)

/-- One constant is the derivative of `u` wherever `u` is defined nearby, and `D[u, x]` reads it. -/
theorem PiecewiseLinear.reads
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (rd : ReadsDerivative I) {f : String}
    (h : I.ext.pred ⟨"osr1", "piecewiseLinear"⟩
      [⟨fun v => I.ext.fn f [v], fun v => I.ext.fnDefined f [v]⟩] []) :
    ∃ a : 𝕜, a ≠ 0 ∧ ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined f [v]) → ∀ᶠ v in 𝓝 t,
      HasDerivAt (fun v => I.ext.fn f [v]) a v ∧
      I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn f [v]] [v] = a ∧
      I.ext.fnDefined f [v] ∧ (∃ v, I.ext.fnDefined f [v]) ∧
      I.ext.bindDefined ⟨"calculus1", "diff"⟩
        [⟨fun v => I.ext.fn f [v], fun v => I.ext.fnDefined f [v]⟩] [v] := by
  obtain ⟨a, ha, h⟩ := (hP _ _).1 h
  refine ⟨a, ha, fun t ht => ht.eventually_nhds.mono fun v hv => ?_⟩
  have h1 : HasDerivAt (fun v => I.ext.fn f [v]) a v := h v hv
  obtain ⟨h2, h3⟩ := rd.at hv h1.differentiableAt
  exact ⟨h1, h3.unique h1, hv.self_of_nhds, h2⟩

/-- `b u - a v` is locally constant. -/
theorem PiecewiseLinear.apart {u v : 𝕜 → 𝕜} {a b t : 𝕜} (hu : ∀ᶠ y in 𝓝 t, HasDerivAt u a y)
    (hv : ∀ᶠ y in 𝓝 t, HasDerivAt v b y) :
    ∀ᶠ y in 𝓝 t, b * u y + -1 * a * v y = b * u t + -1 * a * v t :=
  eventually_const_of_deriv ((hu.and hv).mono fun y hy =>
    ((hy.1.const_mul b).add (hy.2.const_mul (-1 * a))).congr_deriv (by ring))

end OSR.Toolkit
