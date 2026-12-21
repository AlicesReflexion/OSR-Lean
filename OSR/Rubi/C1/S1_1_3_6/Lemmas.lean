module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_6

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

theorem ivalCast (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl

theorem ivalm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.ivalm1

theorem intShiftm1 (k : ℤ) : intValue? ((k : ℝ) + (-1)) = some (k + (-1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.ivalm1
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.intShiftm1

theorem intShift1 (k : ℤ) : intValue? ((k : ℝ) + (1)) = some (k + (1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.ivalm1
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.intShiftm1
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.intShift1
attribute [local simp] _root_.OSR.Rubi.S1_1_3_6.ivalCast

theorem intSum (m n : ℤ) : intValue? ((m:ℝ)+(n:ℝ)) = some (m+n) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)

theorem intDiff (m n : ℤ) : intValue? ((m:ℝ)+ -(n:ℝ)) = some (m-n) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

theorem intDiffSucc (m n : ℤ) : intValue? ((m:ℝ)+ -(n:ℝ) + 1) = some (m-n+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

end OSR.Rubi.S1_1_3_6
