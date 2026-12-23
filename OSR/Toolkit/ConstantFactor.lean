module

public import OSR.Toolkit.FactorReduction

@[expose] public section

/-!
# A factor with one value in front of an integral

Some of Rubi's results are `C(x) ∫ H(x) dx`, where `C` contains an arbitrary function `v(x)`, for
instance `C = (a v(x)) ^ p / v(x) ^ p`.  Nothing is known about the derivative of `v`, which may
even jump.  Such a rule holds if `C` has the same value at all points where the integrand is
defined (`Laws.reduction_const`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The value of `C ψ` where `ψ` is replaced by an antiderivative `Φ`. -/
theorem Laws.read_mul_hole (L : Laws I P) {C : Expr} {n : String}
    (hn : n ≠ "x" ∧ holeFree [n] C = true) (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    evalF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n)) =
        val I P (Function.update env "x" v) C * Φ n v ∧
      (Dom I P (Function.update env "x" v) C →
        DefinedF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n))) := by
  have e : val I P (recEnv env [n] Φ "x" v) C = val I P (Function.update env "x" v) C ∧
      (Dom I P (recEnv env [n] Φ "x" v) C ↔ Dom I P (Function.update env "x" v) C) := by
    refine L.val_congr C fun m hm => ?_
    have hm' := List.all_eq_true.1 hn.2 m hm
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hm'
    by_cases hx : m = "x"
    · subst hx
      simp [recEnv]
    · simp only [recEnv, Function.update_of_ne hx, hm', ite_false]
  have hv : recEnv env [n] Φ "x" v n = Φ n v := by simp [recEnv, Function.update_of_ne hn.1]
  refine ⟨?_, fun h => (L.read _ _).2.2 ⟨e.2.2 h, trivial⟩⟩
  rw [(L.read _ _).1, ← e.1, ← hv]
  rfl

/-- **A constant factor.**  Wherever the integrand is defined, the factor `C` is defined, `C H` is
the integrand, and `C` has the same value at any two such points. -/
theorem Laws.reduction_const [CharZero 𝕜] (L : Laws I P) {cs : List Cond} {F C H : Expr}
    {n : String} (hn : n ≠ "x" ∧ holeFree [n] C = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
        Doms I P (Function.update env "x" x) [(n, H)] ∧ Dom I P (Function.update env "x" x) C ∧
          val I P (Function.update env "x" x) C * val I P (Function.update env "x" x) H =
            val I P (Function.update env "x" x) F)
    (hC : ∀ env : String → 𝕜, Conds I P env cs → ∀ x y : 𝕜,
      Dom I P (Function.update env "x" x) F → Dom I P (Function.update env "x" y) F →
        val I P (Function.update env "x" x) C = val I P (Function.update env "x" y) C) :
    AntiderivRecHoldsF I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  intro env hc t hF
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hF' : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F :=
    hF.mono fun v hv => (L.read _ _).2.1 hv
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hF'.mono fun v hv => (L.read _ _).2.2 (h env (hc' cs hc) v hv).1.1
  have ht := hF'.self_of_nhds
  refine ⟨hF'.mono fun v hv =>
    (L.read_mul_hole hn env Φ v).2 (h env (hc' cs hc) v hv).2.1, ?_⟩
  have hd := (hΦ (n, H) (by simp)).const_mul (val I P (Function.update env "x" t) C)
  have hf : (fun v => evalF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n))) =ᶠ[𝓝 t]
      fun v => val I P (Function.update env "x" t) C * Φ n v := hF'.mono fun v hv' => by
    show evalF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n)) = _
    rw [(L.read_mul_hole hn env Φ v).1, hC env (hc' cs hc) v t hv' ht]
  refine (hd.congr_of_eventuallyEq hf).congr_deriv ?_
  rw [(L.read _ _).1, (L.read _ _).1]
  exact (h env (hc' cs hc) t ht).2.2

/-! ### Parameters for which a rule fails -/

/-- The rule `∫ F = G`, with the integrals `ints` in `G`, holds for the parameters `env`. -/
def AntiderivRecAt (I : Interp 𝕜) (P : PowerExt I) (env : String → 𝕜) (F G : Expr)
    (ints : List (String × Expr)) : Prop :=
  ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) F) →
      (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1) (evalF I P (Function.update env "x" t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (ints.map (·.1)) Φ "x" v) G) ∧
            HasDerivAt (fun v => evalF I P (recEnv env (ints.map (·.1)) Φ "x" v) G)
              (evalF I P (Function.update env "x" t) F) t

/-- A rule fails if its integrand has a value and its integral has none. -/
theorem Laws.not_at_of_integral (L : Laws I P) {env : String → 𝕜} {F G H : Expr} {n : String}
    (hF : ∀ v : 𝕜, Dom I P (Function.update env "x" v) F)
    (hH : ∀ v : 𝕜, ¬ Dom I P (Function.update env "x" v) H) :
    ¬ AntiderivRecAt I P env F G [(n, H)] := fun h =>
  hH 0 ((L.read _ _).2.1 ((h 0 (.of_forall fun v => (L.read _ _).2.2 (hF v))).1 _
    (List.mem_singleton.2 rfl)).self_of_nhds)

/-- A rule `C(x) ∫ H dx` fails if `C` jumps at a point where the integrand has a value: with an
antiderivative that is `1` there, the result is not even continuous. -/
theorem Laws.not_at_of_jump (L : Laws I P) {env : String → 𝕜} {F C H : Expr} {n : String}
    (hn : n ≠ "x" ∧ holeFree [n] C = true)
    (hF : ∀ v : 𝕜, Dom I P (Function.update env "x" v) F) {c₀ c₁ : 𝕜} (hc : c₀ ≠ c₁)
    (h₀ : val I P (Function.update env "x" 0) C = c₀)
    (h₁ : ∀ v : 𝕜, v ≠ 0 → val I P (Function.update env "x" v) C = c₁) :
    ¬ AntiderivRecAt I P env F (.app2 .mul C (.var n)) [(n, H)] := fun h => by
  let b := evalF I P (Function.update env "x" 0) H
  have hΦ : HasDerivAt (fun v : 𝕜 => b * v + 1) b 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).const_mul b).add_const 1
  have d := ((h 0 (.of_forall fun v => (L.read _ _).2.2 (hF v))).2 (fun _ v => b * v + 1)
    fun i hi => by obtain rfl := List.mem_singleton.1 hi; exact hΦ).2.continuousAt
  have t₀ : Tendsto (fun v => evalF I P (recEnv env [n] (fun _ v => b * v + 1) "x" v)
      (.app2 .mul C (.var n))) (𝓝[≠] 0) (𝓝 c₀) := by
    have := d.tendsto
    simp only [List.map_cons, List.map_nil] at this
    rw [(L.read_mul_hole hn env _ 0).1, h₀, mul_zero, zero_add, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t₁ : Tendsto (fun v => evalF I P (recEnv env [n] (fun _ v => b * v + 1) "x" v)
      (.app2 .mul C (.var n))) (𝓝[≠] 0) (𝓝 c₁) := by
    have : Tendsto (fun v => c₁ * (b * v + 1)) (𝓝[≠] 0) (𝓝 c₁) := by
      simpa only [mul_zero, zero_add, mul_one] using
        (hΦ.continuousAt.tendsto.const_mul c₁).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine this.congr' (eventually_nhdsWithin_of_forall fun v hv => ?_)
    exact ((L.read_mul_hole hn env _ v).1.trans (by rw [h₁ v hv])).symm
  exact hc (tendsto_nhds_unique t₀ t₁)

end OSR.Toolkit
