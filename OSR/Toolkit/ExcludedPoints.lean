module

public import OSR.HeadSemantics

@[expose] public section

/-!
# Rules that leave out points

A rule with `CRule.excluded` is stated for the integrand `away F es` and with its excluded points
isolated (`OSR.HeadSemantics`).

* `antiderivHoldsUnderF_away` and its siblings read the statement off: it is the ordinary one with
  one more hypothesis, that near `t` every excluded expression is defined and not `0`.
* `eventually_ne_zero_linear` and `eventually_ne_zero_of_hasDerivAt` show that points are isolated:
  the zero of `a + b x` with `b ≠ 0`, and a zero with a nonzero derivative.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `a + b x` with `b ≠ 0` has no zero near `t`, except possibly `t`. -/
theorem eventually_ne_zero_linear (a : 𝕜) {b : 𝕜} (hb : b ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, a + b * v ≠ 0 :=
  ((((hasDerivAt_id t).const_mul b).const_add a).eventually_ne (by simpa using hb)).mono
    fun _ h => by simpa using h

/-- `f` has no zero near `t`, except possibly `t`, if `f` is continuous and not `0` at `t` or has
a nonzero derivative there. -/
theorem eventually_ne_zero_of_hasDerivAt {f : 𝕜 → 𝕜} {f' t : 𝕜} (h : HasDerivAt f f' t)
    (h0 : f t = 0 → f' ≠ 0) : ∀ᶠ v in 𝓝[≠] t, f v ≠ 0 := by
  by_cases ht : f t = 0
  · exact h.eventually_ne (h0 ht)
  · exact (h.continuousAt.eventually_ne ht).filter_mono nhdsWithin_le_nhds

variable {I : Interp 𝕜} {P : PowerExt I} {x : String} {cs : List Cond} {F G : Expr}
  {es : List Expr} {ints subs : List (String × Expr)}

/-- Near `t`, `F` is defined and every excluded expression is defined and not `0`. -/
def NearAway (I : Interp 𝕜) (P : PowerExt I) (env : String → 𝕜) (x : String) (t : 𝕜) (F : Expr)
    (es : List Expr) : Prop :=
  ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F ∧
    ∀ e ∈ es, DefinedF I P (Function.update env x v) e ∧
      evalF I P (Function.update env x v) e ≠ 0

theorem antiderivHoldsUnderF_away :
    AntiderivHoldsUnderF I P x cs (away F es) G ↔
      ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜, NearAway I P env x t F es →
        (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) G) ∧
          HasDerivAt (fun v => evalF I P (Function.update env x v) G)
            (evalF I P (Function.update env x t) F) t := by
  simp only [AntiderivHoldsUnderF, NearAway, definedF_away, evalF_away]

theorem antiderivRecHoldsF_away :
    AntiderivRecHoldsF I P x cs (away F es) G ints ↔
      ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜, NearAway I P env x t F es →
        (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) i.2) ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          (∀ i ∈ ints, HasDerivAt (Φ i.1) (evalF I P (Function.update env x t) i.2) t) →
            (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (ints.map (·.1)) Φ x v) G) ∧
              HasDerivAt (fun v => evalF I P (recEnv env (ints.map (·.1)) Φ x v) G)
                (evalF I P (Function.update env x t) F) t := by
  simp only [AntiderivRecHoldsF, NearAway, definedF_away, evalF_away]

theorem antiderivSubstHoldsF_away :
    AntiderivSubstHoldsF I P x cs (away F es) G ints subs ↔
      ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜, NearAway I P env x t F es →
        (∀ i ∈ ints, (∀ᶠ v in 𝓝 t, ∀ g, subs.lookup i.1 = some g →
            DefinedF I P (Function.update env x v) g) ∧
          ∀ᶠ u in 𝓝 (substAtF I P env subs x i.1 t),
            DefinedF I P (Function.update env x u) i.2) ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          (∀ i ∈ ints, HasDerivAt (Φ i.1)
            (evalF I P (Function.update env x (substAtF I P env subs x i.1 t)) i.2)
            (substAtF I P env subs x i.1 t)) →
            (∀ᶠ v in 𝓝 t, DefinedF I P (substEnvF I P env (ints.map (·.1)) subs Φ x v) G) ∧
              HasDerivAt (fun v => evalF I P (substEnvF I P env (ints.map (·.1)) subs Φ x v) G)
                (evalF I P (Function.update env x t) F) t := by
  simp only [AntiderivSubstHoldsF, NearAway, definedF_away, evalF_away]

theorem antiderivSharedHoldsF_away :
    AntiderivSharedHoldsF I P x cs (away F es) G ints ↔
      ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜, NearAway I P env x t F es →
        ∀ Φ : String → 𝕜 → 𝕜,
          (∀ i ∈ ints, HasDerivAt (Φ i.1)
            (evalF I P (recEnv env (ints.map (·.1)) Φ x t) i.2) t) →
            (∀ i ∈ ints, ∀ᶠ v in 𝓝 t,
              DefinedF I P (recEnv env (ints.map (·.1)) Φ x v) i.2) ∧
            (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (ints.map (·.1)) Φ x v) G) ∧
              HasDerivAt (fun v => evalF I P (recEnv env (ints.map (·.1)) Φ x v) G)
                (evalF I P (Function.update env x t) F) t := by
  simp only [AntiderivSharedHoldsF, NearAway, definedF_away, evalF_away]

end OSR.Toolkit
