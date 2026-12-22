module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_5

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus Filter Topology
open OSR.IntegrationNum1
open IntegrationNum1

theorem readNext {z : ℂ} {k : ℤ} (h : intValue? z = some k) :
    intValue? (z+1) = some (k+1) := by
  apply (intValue?_eq _ _).2
  rw [(intValue?_eq _ _).1 h]
  push_cast
  rfl

end

end OSR.Rubi.S3_5
