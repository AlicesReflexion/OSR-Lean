module

public import OSR.IntegrationFindings
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Splitting logarithms, and constant factors of their arguments -/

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

section
open OSR OSR.Calculus Filter Topology

abbrev lp38CBase_v (s : String) : Expr := .var s

abbrev lp38CBase_add (a b : Expr) : Expr := .app2 .add a b

abbrev lp38CBase_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev z (s : String) : Cond := .eq (lp38CBase_v s) (.int 0)

abbrev eq0 (e : Expr) : Cond := .eq e (.int 0)

/-- Compile a disjunction of two sets of required conditions into ordinary OSR conditions. -/
def either (p q : List Cond) : List Cond := p.flatMap fun a => q.map (.or a)

def All (env : String → ℂ) (cs : List Cond) : Prop := ∀ c ∈ cs, c.Holds Interp.complex env

theorem either_iff {p q : List Cond} {env : String → ℂ} : All env (either p q) ↔ All env p ∨ All env q := by
  constructor
  · intro h
    by_cases hp : All env p
    · exact Or.inl hp
    · right
      simp only [All,not_forall] at hp
      obtain ⟨a,ha,na⟩ := hp
      intro b hb
      exact (h (.or a b) (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)).resolve_left na
  · intro ok c hc
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    rcases ok with hp|hq
    · exact Or.inl (hp a ha)
    · exact Or.inr (hq b hb)

abbrev constFactor (u : Expr) (p : String) : Cond :=
  eq0 (lp38CBase_add (lp38CBase_v "a") (lp38CBase_mul (lp38CBase_v "b") (.app1 .ln (lp38CBase_mul (lp38CBase_v "c") (.pow u (lp38CBase_v p))))))

def restrict (r : CRule) (suffix : String) (cs : List Cond) : CRule :=
  {r with id := r.id ++ suffix, conditions := r.conditions ++ cs}

theorem extra {r : CRule} {suffix : String} {cs : List Cond} {env : String → ℂ}
    (guards : All env (restrict r suffix cs).conditions) : All env cs :=
  fun c hc => guards c (List.mem_append_right _ hc)

end

end OSR.Toolkit
