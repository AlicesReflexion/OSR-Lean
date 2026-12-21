module

public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.Interp
public import OSR.Rubi.C4.S4_5_2_1.Stated
public import OSR.Rubi.C4.S4_5_4_1.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp48ElementaryWitnesses
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp48ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp48ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp48ElementaryWitnesses_intT _root_.OSR.Toolkit.lp48ElementaryWitnesses_intS _root_.OSR.Toolkit.lp48ElementaryWitnesses_intO _root_.OSR.Toolkit.lp48ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp48ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp48ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp48ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp48ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp48ElementaryWitnesses_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp48ElementaryWitnesses_one_defined (F G H : Expr) (cs : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" cs F G [("I1",H)])
    (env : String → ℝ) (gs : ∀ c ∈ cs, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) F) :
    ∃ Φ, Defined .real (recEnv env ["I1"] Φ "x" t) G := by
  let k := eval .real (Function.update env "x" t) H
  refine ⟨fun _ v => k*v, ((valid env gs t source).2 _ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' t).const_mul k

theorem r4521c21_a_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_5_2_1.rule21.conditions ++ extra) Rubi.S4_5_2_1.rule21.body Rubi.S4_5_2_1.rule21.result Rubi.S4_5_2_1.rule21.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_5_2_1.rule21.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_5_2_1.rule21.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp48ElementaryWitnesses_one_defined Rubi.S4_5_2_1.rule21.body Rubi.S4_5_2_1.rule21.result Rubi.S4_5_2_1.rule21.integrals[0]!.2 _ valid env gs t hs
  norm_num [Rubi.S4_5_2_1.rule21,Defined,eval,Interp.real,recEnv] at h
  tauto

theorem r4541c20_a_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_5_4_1.rule20.conditions ++ extra) Rubi.S4_5_4_1.rule20.body Rubi.S4_5_4_1.rule20.result Rubi.S4_5_4_1.rule20.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_5_4_1.rule20.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_5_4_1.rule20.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp48ElementaryWitnesses_one_defined Rubi.S4_5_4_1.rule20.body Rubi.S4_5_4_1.rule20.result Rubi.S4_5_4_1.rule20.integrals[0]!.2 _ valid env gs t hs
  norm_num [Rubi.S4_5_4_1.rule20,Defined,eval,Interp.real,recEnv] at h
  tauto

theorem r4541c21_a_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_5_4_1.rule21.conditions ++ extra) Rubi.S4_5_4_1.rule21.body Rubi.S4_5_4_1.rule21.result Rubi.S4_5_4_1.rule21.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_5_4_1.rule21.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_5_4_1.rule21.body) : env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp48ElementaryWitnesses_one_defined Rubi.S4_5_4_1.rule21.body Rubi.S4_5_4_1.rule21.result Rubi.S4_5_4_1.rule21.integrals[0]!.2 _ valid env gs t hs
  norm_num [Rubi.S4_5_4_1.rule21,Defined,eval,Interp.real,recEnv] at h
  tauto

end

end OSR.Toolkit
