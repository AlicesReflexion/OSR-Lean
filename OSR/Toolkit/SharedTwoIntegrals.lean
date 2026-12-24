module

public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.SharedIntegrals

@[expose] public section

/-! # Integration by parts where the second integrand contains the first integral

The result is `W(x) I1 + φ(x) I2` with a locally constant `φ`, and `I2` is the integral of `K`, which contains `I1`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem Laws.shared_two (L : Laws I P) {cs : List Cond} {F G H K : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F) → ∃ (W φ : 𝕜 → 𝕜) (W' : 𝕜),
        (∀ v y z : 𝕜, val I P (Function.update (fun k => if k = "I1" then y else if k = "I2" then z else env k) "x" v) G =
          W v * y + φ v * z) ∧
        HasDerivAt W W' t ∧ HasDerivAt φ 0 t ∧
        (∀ y z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then y else if k = "I2" then z else env k) "x" t) H) ∧
        (∀ y z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then y else if k = "I2" then z else env k) "x" t) K) ∧
        (∀ y z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then y else if k = "I2" then z else env k) "x" t) G) ∧
        (∀ y z : 𝕜, W t * val I P (Function.update (fun k => if k = "I1" then y else if k = "I2" then z else env k) "x" t) H =
          val I P (Function.update env "x" t) F) ∧
        ∀ y z : 𝕜, W' * y + φ t *
          val I P (Function.update (fun k => if k = "I1" then y else if k = "I2" then z else env k) "x" t) K = 0) :
    AntiderivSharedHoldsF I P "x" cs F G [("I1", H), ("I2", K)] := by
  intro env hc t hF Φ hΦ
  have hF' : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F := hF.mono fun v hv => (L.read _ _).2.1 hv
  have hN := hF'.eventually_nhds.mono fun v hv => h env (L.conds hc) v hv
  have hen : ∀ v, recEnv env ["I1", "I2"] Φ "x" v =
      Function.update (fun k => if k = "I1" then Φ "I1" v else if k = "I2" then Φ "I2" v else env k) "x" v := by
    intro v
    unfold recEnv
    congr 1
    funext k
    by_cases k1 : k = "I1"
    · simp [k1]
    · by_cases k2 : k = "I2"
      · simp [k2]
      · simp [k1, k2]
  have h1 := hΦ _ (List.mem_cons_self ..)
  have h2 := hΦ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [List.map_cons, List.map_nil, hen] at h1 h2 ⊢
  rw [(L.read _ _).1] at h1 h2
  refine ⟨fun i hi => ?_, hN.mono fun v hv => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hN.mono fun v ⟨_, _, _, _, _, _, hH, _⟩ => (L.read _ _).2.2 (hH _ _)
    · exact hN.mono fun v ⟨_, _, _, _, _, _, _, hK, _⟩ => (L.read _ _).2.2 (hK _ _)
  · obtain ⟨_, _, _, _, _, _, _, _, hG, _⟩ := hv
    exact (L.read _ _).2.2 (hG _ _)
  · obtain ⟨W, φ, W', e, hW, hφ, -, -, -, hv, hw⟩ := hN.self_of_nhds
    rw [(L.read _ F).1, ← hv (Φ "I1" t) (Φ "I2" t)]
    refine (((hW.fun_mul h1).fun_add (hφ.fun_mul h2)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · linear_combination hw (Φ "I1" t) (Φ "I2" t)
    · exact (L.read _ _).1.trans (e v _ _)

end OSR.Toolkit
