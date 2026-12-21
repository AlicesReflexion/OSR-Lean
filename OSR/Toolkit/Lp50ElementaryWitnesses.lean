module

public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp50ElementaryWitnesses
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp50ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp50ElementaryWitnesses_intT _root_.OSR.Toolkit.lp50ElementaryWitnesses_intS _root_.OSR.Toolkit.lp50ElementaryWitnesses_intO _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intF _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintZ _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintTh _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintT _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintS _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintO _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM6 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM4 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM3 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM2 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM1 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem lp50ElementaryWitnesses_one_defined (F G H : Expr) (cs : List Cond)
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

end

end OSR.Toolkit
