module

public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp44ElementaryWitnesses
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp44ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp44ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp44ElementaryWitnesses_intT _root_.OSR.Toolkit.lp44ElementaryWitnesses_intS _root_.OSR.Toolkit.lp44ElementaryWitnesses_intO _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp44ElementaryWitnesses_one_defined (F G H : Expr) (cs : List Cond)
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

theorem r4101c7_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_1.rule7.conditions ++ extra) Rubi.S4_1_0_1.rule7.body Rubi.S4_1_0_1.rule7.result Rubi.S4_1_0_1.rule7.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_1.rule7.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_1.rule7.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp44ElementaryWitnesses_one_defined Rubi.S4_1_0_1.rule7.body Rubi.S4_1_0_1.rule7.result Rubi.S4_1_0_1.rule7.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_1.rule7, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4101c8_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_1.rule8.conditions ++ extra) Rubi.S4_1_0_1.rule8.body Rubi.S4_1_0_1.rule8.result Rubi.S4_1_0_1.rule8.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_1.rule8.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_1.rule8.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp44ElementaryWitnesses_one_defined Rubi.S4_1_0_1.rule8.body Rubi.S4_1_0_1.rule8.result Rubi.S4_1_0_1.rule8.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_1.rule8, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4101c9_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_1.rule9.conditions ++ extra) Rubi.S4_1_0_1.rule9.body Rubi.S4_1_0_1.rule9.result Rubi.S4_1_0_1.rule9.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_1.rule9.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_1.rule9.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp44ElementaryWitnesses_one_defined Rubi.S4_1_0_1.rule9.body Rubi.S4_1_0_1.rule9.result Rubi.S4_1_0_1.rule9.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_1.rule9, Defined, eval, Interp.real,recEnv] at h
  tauto

theorem r4101c10_scale_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_0_1.rule10.conditions ++ extra) Rubi.S4_1_0_1.rule10.body Rubi.S4_1_0_1.rule10.result Rubi.S4_1_0_1.rule10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_0_1.rule10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_0_1.rule10.body) :
    env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := lp44ElementaryWitnesses_one_defined Rubi.S4_1_0_1.rule10.body Rubi.S4_1_0_1.rule10.result Rubi.S4_1_0_1.rule10.integrals[0]!.2 _ valid env gs t source
  norm_num [Rubi.S4_1_0_1.rule10, Defined, eval, Interp.real,recEnv] at h
  tauto

end

end OSR.Toolkit
