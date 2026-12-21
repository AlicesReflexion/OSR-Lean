module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Rewrite
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- The trailing factor is unchanged, so only the two weights need comparing. -/
theorem separate (F H K T : Expr) (cs : List Cond)
    (hk : "x" ∉ K.varList ∧ ∀ h ∈ ["I1"], h ∉ K.varList)
    (hweight : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K ∧ Defined I (Function.update env "x" t) H ∧
        eval I (Function.update env "x" t) F = eval I env K * eval I (Function.update env "x" t) H) :
    AntiderivRecHolds I "x" cs (.app2 .mul F T) (.app2 .mul K (.var "I1")) [("I1", .app2 .mul H T)] := by
  intro env hcs t hF
  obtain ⟨hK, _, he⟩ := hweight env hcs t (show Defined I _ F ∧ Defined I _ T from hF.self_of_nhds).1
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    filter_upwards [hF] with v hv
    rw [Defined] at hv
    exact ⟨(hweight env hcs v hv.1).2.1, hv.2⟩
  · have h := hΦ ("I1", .app2 .mul H T) (by simp)
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined, (eval_recEnv_const hk.1 hk.2 env Φ v).2, hK, true_and]
    · have hf : (fun v => eval I (recEnv env ["I1"] Φ "x" v) (.app2 .mul K (.var "I1"))) =
          fun v => eval I env K * Φ "I1" v := by
        funext v
        simp only [eval, (eval_recEnv_const hk.1 hk.2 env Φ v).1]
        simp [recEnv]
      simp only [List.map_cons, List.map_nil, hf]
      rw [eval, he, mul_assoc]
      exact h.const_mul _

end

end OSR.Toolkit
