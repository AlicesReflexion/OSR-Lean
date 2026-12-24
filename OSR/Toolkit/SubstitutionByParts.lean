module

public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # A substitution with an additional term in the result -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `∫ F dx = A(x) + c Φ(y(x))` for `Φ' = H`, as after an integration by parts. -/
theorem Laws.subst_near_add (L : Laws I P) {x n : String} {cs : List Cond} {F G H g : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F) → ∃ (y A : 𝕜 → 𝕜) (y' A' c : 𝕜),
        HasDerivAt y y' t ∧ HasDerivAt A A' t ∧
        (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) g) ∧
        (∀ v, val I P (Function.update env x v) g = y v) ∧
        (∀ᶠ w in 𝓝 (y t), Dom I P (Function.update env x w) H) ∧
        val I P (Function.update env x t) F = A' + c * (val I P (Function.update env x (y t)) H * y') ∧
        ∀ᶠ v in 𝓝 t, ∀ Φ : String → 𝕜 → 𝕜,
          Dom I P (Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v) G ∧
          val I P (Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v) G =
            A v + c * Φ n (y v)) :
    AntiderivSubstHoldsF I P x cs F G [(n, H)] [(n, g)] := by
  intro env hc t hF
  obtain ⟨y, A, y', A', c, hy, hA, hg, e, hH, hv, hG⟩ :=
    h env (L.conds hc) t (hF.mono fun v hv => (L.read _ _).2.1 hv)
  have hat : ∀ v, substAtF I P env [(n, g)] x n v = y v :=
    fun v => by simpa [substAtF] using (L.read _ g).1.trans (e v)
  have hen : ∀ (Φ : String → 𝕜 → 𝕜) v, substEnvF I P env [n] [(n, g)] Φ x v =
      Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v := by
    intro Φ v
    unfold substEnvF
    congr 1
    funext k
    by_cases hk : k ∈ [n]
    · obtain rfl := List.mem_singleton.1 hk
      simp [hat]
    · simp [hk]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hG.mono fun v hv => ?_, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    refine ⟨hg.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact (L.read _ _).2.2 hv
    · simp only [hat]
      exact hH.mono fun w hw => (L.read _ _).2.2 hw
  · simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).2.2 (hv Φ).1
  · have hΦ := hΦ (n, H) (by simp)
    simp only [hat] at hΦ
    have h1 := hA.fun_add ((hΦ.comp t hy).const_mul c)
    rw [(L.read _ H).1, ← hv, ← (L.read _ F).1] at h1
    refine h1.congr_of_eventuallyEq (hG.mono fun v hv => ?_)
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).1.trans (hv Φ).2

end OSR.Toolkit
