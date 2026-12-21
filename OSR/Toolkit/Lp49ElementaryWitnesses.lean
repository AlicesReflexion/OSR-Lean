module

public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp49ElementaryWitnesses
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp49ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp49ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp49ElementaryWitnesses_intT _root_.OSR.Toolkit.lp49ElementaryWitnesses_intS _root_.OSR.Toolkit.lp49ElementaryWitnesses_intO _root_.OSR.Toolkit.lp49ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp49ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp49ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp49ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp49ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp49ElementaryWitnesses_intF _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintZ _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintTh _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintT _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintS _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintO _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintM6 _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintM4 _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintM3 _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintM2 _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintM1 _root_.OSR.Toolkit.lp49ElementaryWitnesses_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem resultDefined {K : Type} [NontriviallyNormedField K] (I : Interp K)
    (F G H J : Expr) (cs : List Cond)
    (valid : AntiderivRecHolds I "x" cs F G [("I1",H),("I2",J)])
    (env : String → K) (gs : ∀ c ∈ cs,c.Holds I env) (t : K)
    (source : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) :
    ∃ Φ,Defined I (recEnv env ["I1","I2"] Φ "x" t) G := by
  let k := fun (i : String) => eval I (Function.update env "x" t) (if i="I1" then H else J)
  refine ⟨fun i v => k i*v,((valid env gs t source).2 _ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · simpa [k] using (hasDerivAt_id' t).const_mul (k "I1")
  · simpa [k] using (hasDerivAt_id' t).const_mul (k "I2")

def lp49ElementaryWitnesses_AdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0

end

end OSR.Toolkit
