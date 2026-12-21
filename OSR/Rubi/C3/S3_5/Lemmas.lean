module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.LocalSimp.Lp38MiscLog
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_5

section
attribute [local simp] _root_.OSR.Toolkit.lp38MiscLog_readZero _root_.OSR.Toolkit.lp38MiscLog_readNegOne _root_.OSR.Toolkit.readCastNext _root_.OSR.Toolkit.lp38MiscLog_readCast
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

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem clog2 : Complex.log 2 ≠ 0 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

end

end OSR.Rubi.S3_5
