module

public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp45ElementaryWitnesses
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp45ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp45ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp45ElementaryWitnesses_intT _root_.OSR.Toolkit.lp45ElementaryWitnesses_intS _root_.OSR.Toolkit.lp45ElementaryWitnesses_intO _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp45ElementaryWitnesses_one_defined (F G H : Expr) (cs : List Cond)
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

theorem r4102c11_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_2.rule11.conditions ++ extra) Rubi.S4_1_0_2.rule11.body Rubi.S4_1_0_2.rule11.result Rubi.S4_1_0_2.rule11.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_2.rule11.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_2.rule11.body) :
    env "b" ≠ 0 ∨ env "n" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp45ElementaryWitnesses_one_defined Rubi.S4_1_0_2.rule11.body Rubi.S4_1_0_2.rule11.result Rubi.S4_1_0_2.rule11.integrals[0]!.2 _ valid env gs t source
  by_contra! hz
  norm_num [Rubi.S4_1_0_2.rule11, Defined, eval, Interp.real,recEnv,hz.1,hz.2] at h

theorem r4102c24_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_2.rule24.conditions ++ extra) Rubi.S4_1_0_2.rule24.body Rubi.S4_1_0_2.rule24.result Rubi.S4_1_0_2.rule24.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_2.rule24.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_2.rule24.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp45ElementaryWitnesses_one_defined Rubi.S4_1_0_2.rule24.body Rubi.S4_1_0_2.rule24.result Rubi.S4_1_0_2.rule24.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_2.rule24, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4102c25_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_2.rule25.conditions ++ extra) Rubi.S4_1_0_2.rule25.body Rubi.S4_1_0_2.rule25.result Rubi.S4_1_0_2.rule25.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_2.rule25.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_2.rule25.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp45ElementaryWitnesses_one_defined Rubi.S4_1_0_2.rule25.body Rubi.S4_1_0_2.rule25.result Rubi.S4_1_0_2.rule25.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_2.rule25, Defined, eval, Interp.real,recEnv] at h
  tauto

end

end OSR.Toolkit
