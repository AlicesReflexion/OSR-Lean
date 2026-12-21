module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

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

def zeroAffine : List Cond := either [z "a",z "b"] [z "e",constFactor (lp38CBase_v "d") "n"]

def zeroBinomial : List Cond := either [z "a",z "b"] [.or (z "e") (z "n"),constFactor (lp38CBase_add (lp38CBase_v "d") (lp38CBase_v "e")) "p"]

def flatQuadratic : List Cond := either [z "e"] [eq0 (lp38CBase_mul (lp38CBase_v "b") (lp38CBase_v "g")),eq0 (lp38CBase_add (lp38CBase_mul (lp38CBase_v "b") (lp38CBase_v "f")) (lp38CBase_mul (lp38CBase_v "a") (lp38CBase_v "g")))]

def flatWeighted : List Cond := [.or (z "e") (z "b")]

def flatMixed : List Cond := either zeroAffine (either [z "m",.eq (lp38CBase_v "f") (.int 1)] [z "m",.or (z "e") (z "b")])

def restrict (r : CRule) (suffix : String) (cs : List Cond) : CRule :=
  {r with id := r.id ++ suffix, conditions := r.conditions ++ cs}

theorem extra {r : CRule} {suffix : String} {cs : List Cond} {env : String → ℂ}
    (guards : All env (restrict r suffix cs).conditions) : All env cs :=
  fun c hc => guards c (List.mem_append_right _ hc)

end

end OSR.Toolkit
