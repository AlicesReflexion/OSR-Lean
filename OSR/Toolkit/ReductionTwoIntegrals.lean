module

public import OSR.Toolkit.FactorSlope

@[expose] public section

/-! # Results with a boundary term, locally constant factors, and up to two integrals

The result is `A(x) + ψ(x) ∫ H₁ dx + φ(x) ∫ H₂ dx`, where `ψ` and `φ` have the derivative 0 (`Laws.rec_two`), or without the
first integral (`Laws.rec_one`). -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem Laws.rec_two (L : Laws I P) {x n₁ n₂ : String} {cs : List Cond} {F G H₁ H₂ : Expr} (hn : n₁ ≠ n₂)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F) → ∃ (A ψ φ : 𝕜 → 𝕜) (A' : 𝕜),
        (∀ v z₁ z₂ : 𝕜,
          val I P (Function.update (fun k => if k = n₁ then z₁ else if k = n₂ then z₂ else env k) x v) G =
            A v + ψ v * z₁ + φ v * z₂) ∧
        HasDerivAt A A' t ∧ HasDerivAt ψ 0 t ∧ HasDerivAt φ 0 t ∧
        Dom I P (Function.update env x t) H₁ ∧ Dom I P (Function.update env x t) H₂ ∧
        (∀ z₁ z₂ : 𝕜,
          Dom I P (Function.update (fun k => if k = n₁ then z₁ else if k = n₂ then z₂ else env k) x t) G) ∧
        A' + ψ t * val I P (Function.update env x t) H₁ + φ t * val I P (Function.update env x t) H₂ =
          val I P (Function.update env x t) F) :
    AntiderivRecHoldsF I P x cs F G [(n₁, H₁), (n₂, H₂)] := by
  intro env hc t hF
  have hF' : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F := hF.mono fun v hv => (L.read _ _).2.1 hv
  have hN := hF'.eventually_nhds.mono fun v hv => h env (L.conds hc) v hv
  have hen : ∀ (Φ : String → 𝕜 → 𝕜) v, recEnv env [n₁, n₂] Φ x v =
      Function.update (fun k => if k = n₁ then Φ n₁ v else if k = n₂ then Φ n₂ v else env k) x v := by
    intro Φ v
    unfold recEnv
    congr 1
    funext k
    by_cases k1 : k = n₁
    · subst k1
      simp
    · by_cases k2 : k = n₂
      · subst k2
        simp [k1]
      · simp [k1, k2]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hN.mono fun v hv => ?_, ?_⟩⟩
  · rcases List.mem_cons.1 hi with rfl | hi
    · exact hN.mono fun v ⟨_, _, _, _, _, _, _, _, h1, _⟩ => (L.read _ _).2.2 h1
    · obtain rfl := List.mem_singleton.1 hi
      exact hN.mono fun v ⟨_, _, _, _, _, _, _, _, _, h2, _⟩ => (L.read _ _).2.2 h2
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hG, _⟩ := hv
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).2.2 (hG _ _)
  · obtain ⟨A, ψ, φ, A', e, hA, hψ, hφ, -, -, -, hv⟩ := hN.self_of_nhds
    have k1 := hΦ (n₁, H₁) (by simp)
    have k2 := hΦ (n₂, H₂) (by simp)
    rw [(L.read _ H₁).1] at k1
    rw [(L.read _ H₂).1] at k2
    rw [(L.read _ F).1, ← hv]
    refine (((hA.fun_add (hψ.fun_mul k1)).fun_add (hφ.fun_mul k2)).congr_deriv (by ring)).congr_of_eventuallyEq
      (.of_forall fun v => ?_)
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).1.trans (e v _ _)

theorem Laws.rec_one (L : Laws I P) {x n : String} {cs : List Cond} {F G H : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F) → ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
        (∀ v z : 𝕜, val I P (Function.update (fun k => if k = n then z else env k) x v) G = A v + φ v * z) ∧
        HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
        Dom I P (Function.update env x t) H ∧
        (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = n then z else env k) x t) G) ∧
        A' + φ t * val I P (Function.update env x t) H = val I P (Function.update env x t) F) :
    AntiderivRecHoldsF I P x cs F G [(n, H)] := by
  intro env hc t hF
  have hF' : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F := hF.mono fun v hv => (L.read _ _).2.1 hv
  have hN := hF'.eventually_nhds.mono fun v hv => h env (L.conds hc) v hv
  have hen : ∀ (Φ : String → 𝕜 → 𝕜) v, recEnv env [n] Φ x v =
      Function.update (fun k => if k = n then Φ n v else env k) x v := by
    intro Φ v
    unfold recEnv
    congr 1
    funext k
    by_cases k1 : k = n
    · simp [k1]
    · simp [k1]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hN.mono fun v hv => ?_, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hN.mono fun v ⟨_, _, _, _, _, _, h1, _⟩ => (L.read _ _).2.2 h1
  · obtain ⟨_, _, _, _, _, _, _, hG, _⟩ := hv
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).2.2 (hG _)
  · obtain ⟨A, φ, A', e, hA, hφ, -, -, hv⟩ := hN.self_of_nhds
    have k1 := hΦ (n, H) (by simp)
    rw [(L.read _ H).1] at k1
    rw [(L.read _ F).1, ← hv]
    refine ((hA.fun_add (hφ.fun_mul k1)).congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).1.trans (e v _)

end OSR.Toolkit
