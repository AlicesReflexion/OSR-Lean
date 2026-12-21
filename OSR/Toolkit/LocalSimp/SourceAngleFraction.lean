module

public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option maxHeartbeats 800000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem int3m_complex_36 : intValue? (-3:ℂ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int2m_complex_36 : intValue? (-2:ℂ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int1m_complex_36 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int0p_complex_36 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int1p_complex_36 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int2p_complex_36 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int3p_complex_36 : intValue? (3:ℂ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int3m_real_36 : intValue? (-3:ℝ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int2m_real_36 : intValue? (-2:ℝ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int1m_real_36 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int0p_real_36 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int1p_real_36 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int2p_real_36 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int3p_real_36 : intValue? (3:ℝ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int3m_complex_37 : intValue? (-3:ℂ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int2m_complex_37 : intValue? (-2:ℂ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int1m_complex_37 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int0p_complex_37 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int1p_complex_37 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int2p_complex_37 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int3p_complex_37 : intValue? (3:ℂ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int3m_real_37 : intValue? (-3:ℝ) = some (-3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int2m_real_37 : intValue? (-2:ℝ) = some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int1m_real_37 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int0p_real_37 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int1p_real_37 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int2p_real_37 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int3p_real_37 : intValue? (3:ℝ) = some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
