module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.RecLin
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp43ElementaryWitnesses
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp43ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp43ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp43ElementaryWitnesses_intT _root_.OSR.Toolkit.lp43ElementaryWitnesses_intS _root_.OSR.Toolkit.lp43ElementaryWitnesses_intO _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def lp43ElementaryWitnesses_AdmitsNonzero (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds .real env) ∧ (∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) r.body) ∧
  eval .real (Function.update env "x" t) r.body ≠ 0

end

end OSR.Toolkit
