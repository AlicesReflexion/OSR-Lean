module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.RecLin
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp42ElementaryWitnesses
public import OSR.Toolkit.Lp42ElementarySupport
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp42ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp42ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp42ElementaryWitnesses_intT _root_.OSR.Toolkit.lp42ElementaryWitnesses_intS _root_.OSR.Toolkit.lp42ElementaryWitnesses_intO _root_.OSR.Toolkit.lp42ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp42ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp42ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp42ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp42ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp42ElementaryWitnesses_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def lp42ElementaryWitnesses_Admits (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds .real env) ∧ ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r.body

/-- Necessary for every admitted point under any parameter-only repair. -/
theorem r4122c69_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (Rubi.S4_1_2_2.rule69.conditions ++ extra) Rubi.S4_1_2_2.rule69.body Rubi.S4_1_2_2.rule69.result Rubi.S4_1_2_2.rule69.integrals)
    (env : String → ℝ) (guards : ∀ g ∈ Rubi.S4_1_2_2.rule69.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) Rubi.S4_1_2_2.rule69.body) :
    env "a" ≠ 0 ∧ env "b" ≠ 0 := by
  obtain ⟨Φ,h⟩ := result_defined .real Rubi.S4_1_2_2.rule69.body Rubi.S4_1_2_2.rule69.result (Rubi.S4_1_2_2.rule69.integrals[0]!).2 (Rubi.S4_1_2_2.rule69.integrals[1]!).2
    (Rubi.S4_1_2_2.rule69.conditions ++ extra) valid env guards t source
  norm_num [Rubi.S4_1_2_2.rule69,Defined,eval,Interp.real,recEnv] at h
  tauto

end

end OSR.Toolkit
