module

public import OSR.Toolkit.AbsoluteFactors

/-! # Two integrals with factors that are constant near each point

* `Laws.reduction_value₂`: `∫ F = C₁ ∫ H₁ + C₂ ∫ H₂` if near each point `C₁` and `C₂` are numbers and
  `F = C₁ H₁ + C₂ H₂`. -/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The value of an expression in which no antiderivative occurs. -/
theorem Laws.read_holeFree {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {C : Expr} {ns : List String} (hn : holeFree ns C = true) (env : String → 𝕜)
    (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    val I P (recEnv env ns Φ "x" v) C = val I P (Function.update env "x" v) C ∧
      (Dom I P (recEnv env ns Φ "x" v) C ↔ Dom I P (Function.update env "x" v) C) := by
  refine L.val_congr C fun m hm => ?_
  have hm' := List.all_eq_true.1 hn m hm
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hm'
  by_cases hx : m = "x"
  · subst hx
    simp [recEnv]
  · simp only [recEnv, Function.update_of_ne hx, hm', ite_false]

/-- **Two factors that are constant near each point.**  Near each point `t` where the integrand is
defined, `C₁` is the number `K₁`, `C₂` is the number `K₂`, and `K₁ H₁ + K₂ H₂` is the integrand. -/
theorem Laws.reduction_value₂ {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) {cs : List Cond} {F C₁ H₁ C₂ H₂ : Expr} {n₁ n₂ : String}
    (hn : (n₁ ≠ "x" ∧ n₂ ≠ "x" ∧ n₁ ≠ n₂) ∧ holeFree [n₁, n₂] C₁ = true ∧ holeFree [n₁, n₂] C₂ = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      Dom I P (Function.update env "x" t) F → ∃ K₁ K₂ : 𝕜, ∀ᶠ x in 𝓝 t,
        Dom I P (Function.update env "x" x) F →
          (Dom I P (Function.update env "x" x) H₁ ∧ Dom I P (Function.update env "x" x) H₂) ∧
            (Dom I P (Function.update env "x" x) C₁ ∧ Dom I P (Function.update env "x" x) C₂) ∧
            (val I P (Function.update env "x" x) C₁ = K₁ ∧ val I P (Function.update env "x" x) C₂ = K₂) ∧
              K₁ * val I P (Function.update env "x" x) H₁ + K₂ * val I P (Function.update env "x" x) H₂ =
                val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F (.app2 .add (.app2 .mul C₁ (.var n₁)) (.app2 .mul C₂ (.var n₂)))
      [(n₁, H₁), (n₂, H₂)] := by
  obtain ⟨⟨hx₁, hx₂, h₁₂⟩, hC₁, hC₂⟩ := hn
  intro env hc t hF
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hF' : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F :=
    hF.mono fun v hv => (L.read _ _).2.1 hv
  obtain ⟨K₁, K₂, hK⟩ := h env (hc' cs hc) t hF'.self_of_nhds
  have hA := hF'.and hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain rfl | rfl := hi
    · exact hA.mono fun v hv => (L.read _ _).2.2 (hv.2 hv.1).1.1
    · exact hA.mono fun v hv => (L.read _ _).2.2 (hv.2 hv.1).1.2
  have r₁ := fun v => L.read_holeFree hC₁ env Φ v
  have r₂ := fun v => L.read_holeFree hC₂ env Φ v
  have w₁ : ∀ v, recEnv env [n₁, n₂] Φ "x" v n₁ = Φ n₁ v := fun v => by
    simp [recEnv, Function.update_of_ne hx₁]
  have w₂ : ∀ v, recEnv env [n₁, n₂] Φ "x" v n₂ = Φ n₂ v := fun v => by
    simp [recEnv, Function.update_of_ne hx₂]
  refine ⟨hA.mono fun v hv => (L.read _ _).2.2
    ⟨⟨(r₁ v).2.2 (hv.2 hv.1).2.1.1, trivial⟩, (r₂ v).2.2 (hv.2 hv.1).2.1.2, trivial⟩, ?_⟩
  have hd := ((hΦ (n₁, H₁) (by simp)).const_mul K₁).add ((hΦ (n₂, H₂) (by simp)).const_mul K₂)
  have hf : (fun v => evalF I P (recEnv env [n₁, n₂] Φ "x" v)
      (.app2 .add (.app2 .mul C₁ (.var n₁)) (.app2 .mul C₂ (.var n₂)))) =ᶠ[𝓝 t]
      (fun v => K₁ * Φ n₁ v) + fun v => K₂ * Φ n₂ v := hA.mono fun v hv => by
    show evalF I P (recEnv env [n₁, n₂] Φ "x" v)
      (.app2 .add (.app2 .mul C₁ (.var n₁)) (.app2 .mul C₂ (.var n₂))) = K₁ * Φ n₁ v + K₂ * Φ n₂ v
    rw [(L.read _ _).1, ← (hv.2 hv.1).2.2.1.1, ← (hv.2 hv.1).2.2.1.2, ← (r₁ v).1, ← (r₂ v).1, ← w₁, ← w₂]
    rfl
  refine (hd.congr_of_eventuallyEq hf).congr_deriv ?_
  have ht := hA.self_of_nhds
  simp only []
  rw [(L.read _ _).1, (L.read _ _).1, (L.read _ _).1]
  exact (ht.2 ht.1).2.2.2

end OSR.Toolkit
