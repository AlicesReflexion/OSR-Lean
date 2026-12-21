module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Toolkit.Lp54AngleProofs
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_6

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : Interp K) (E : String → K)

theorem rule78_real : rule78.Holds .real := Toolkit.expRule _ .arctan _

theorem rule78_complex : rule78.Holds .complex := Toolkit.expRule _ .arctan _

end

end OSR.Rubi.S5_3_6
