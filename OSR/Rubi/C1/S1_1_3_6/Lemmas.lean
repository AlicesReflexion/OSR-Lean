module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_6

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast

theorem intSum (m n : ℤ) : intValue? ((m:ℝ)+(n:ℝ)) = some (m+n) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)

theorem intDiff (m n : ℤ) : intValue? ((m:ℝ)+ -(n:ℝ)) = some (m-n) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

theorem intDiffSucc (m n : ℤ) : intValue? ((m:ℝ)+ -(n:ℝ) + 1) = some (m-n+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

end OSR.Rubi.S1_1_3_6
