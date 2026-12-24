module

public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Substitutions `y = y(x)` in powers of an unknown function

RUBI's rules `∫ q y'(x) H(y(x)) dx = q (∫ H(y) dy)[y = y(x)]` for an `H` made of powers. A power has a value on
an open set, so `H` has values near `y(t)` whenever it has one there, also where `y'(t) = 0`; no condition on `y`
is necessary.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A power of a continuous function has values near a point where it has one. -/
theorem Laws.pow_near (L : Laws I P) {f : 𝕜 → 𝕜} {t p : 𝕜} (hf : ContinuousAt f t) (h : P.powDefined (f t) p) :
    ∀ᶠ v in 𝓝 t, P.powDefined (f v) p :=
  hf.eventually (L.pow.defined_nhds _ _ h)

theorem Laws.pow_continuousAt (L : Laws I P) {f : 𝕜 → 𝕜} {t p : 𝕜} (hf : ContinuousAt f t)
    (h : P.powDefined (f t) p) : ContinuousAt (fun v => P.pow (f v) p) t :=
  (L.pow.deriv _ _ h).continuousAt.comp hf

/-- A rule `∫ F dx = c (∫ H dy)[y = f(x)]` for an unknown function `f` and an `H` with values on an open set. -/
theorem Laws.subst_open (L : Laws I P) (rd : ReadsDerivative I) {n f : String} {cs : List Cond} {F G H : Expr}
    (c : (String → 𝕜) → 𝕜)
    (hF : ∀ env : String → 𝕜, Conds I P env cs → ∀ v, Dom I P (Function.update env "x" v) F →
      (I.ext.fnDefined f [v] ∧ I.ext.bindDefined ⟨"calculus1", "diff"⟩
        [⟨fun v => I.ext.fn f [v], fun v => I.ext.fnDefined f [v]⟩] [v]) ∧
      Dom I P (Function.update env "x" (I.ext.fn f [v])) H ∧
      val I P (Function.update env "x" v) F = c env * (val I P (Function.update env "x" (I.ext.fn f [v])) H *
        I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn f [v]] [v]))
    (hH : ∀ env : String → 𝕜, ∀ w, Dom I P (Function.update env "x" w) H →
      ∀ᶠ w' in 𝓝 w, Dom I P (Function.update env "x" w') H)
    (hG : ∀ env : String → 𝕜, ∀ v z, I.ext.fnDefined f [v] →
      Dom I P (Function.update (fun k => if k = n then z else env k) "x" v) G ∧
      val I P (Function.update (fun k => if k = n then z else env k) "x" v) G = c env * z) :
    AntiderivSubstHoldsF I P "x" cs F G [(n, H)] [(n, .fn f (.args [.var "x"]))] := by
  refine L.subst_near fun env hc t h => ?_
  have h1 := h.mono (hF env hc)
  have k := rd.near (h1.mono fun v hv => hv.1)
  refine ⟨fun v => I.ext.fn f [v], _, c env, k.self_of_nhds, h1.mono fun v hv => ?_, fun v => ?_,
    hH env _ h1.self_of_nhds.2.1, h1.self_of_nhds.2.2, h1.mono fun v hv Φ => ?_⟩
  · read_rule
    exact hv.1.1
  · read_rule
  · have e : (fun k => if k ∈ [n] then Φ k (I.ext.fn f [v]) else env k) =
        fun k => if k = n then Φ n (I.ext.fn f [v]) else env k := by
      funext k
      by_cases hk : k = n <;> simp [hk]
    rw [e]
    exact hG env v _ hv.1.1

/-- `x` is among the bases of the powers `H`: its domain is open. -/
macro "open_powers " L:term : tactic => `(tactic| (
  repeat' first
    | exact Filter.Eventually.of_forall fun _ => trivial
    | (refine Filter.Eventually.and ?_ ?_)
    | (refine Laws.pow_near $L ?_ (by tauto))
    | assumption
    | (refine ContinuousAt.add ?_ ?_)
    | (refine ContinuousAt.mul ?_ ?_)
    | exact continuousAt_const
    | exact continuousAt_id
    | (refine Laws.pow_continuousAt $L ?_ (by tauto))))

end OSR.Toolkit
