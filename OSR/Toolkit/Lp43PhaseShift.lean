module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp43PhaseShift_readNeg (I : Interp K) : I.toInt? (-1:K) = some (-1) :=
  (I.toInt?_eq _ _).2 (by norm_num)

theorem lp43PhaseShift_necessary (I : Interp K) (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) Rubi.S4_1_1_1.rule5.result ↔ env "d" ≠ 0 := by
  simp [Rubi.S4_1_1_1.rule5,Defined,eval,lp43PhaseShift_readNeg]

theorem source_domain (I : Interp K) [CharZero K] (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) Rubi.S4_1_1_1.rule5.body := by
  simp [Rubi.S4_1_1_1.rule5, Defined, eval, lp43PhaseShift_readNeg]

end

end OSR.Toolkit
