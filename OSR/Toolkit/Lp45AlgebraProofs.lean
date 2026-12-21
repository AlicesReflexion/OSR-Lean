module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem lp45AlgebraProofs_next2 (v:K) (m:ℤ) (h:m<0 → v≠0) : v^(m+2) = v^m*v^2 := by
  rw [show m+2=(m+1)+1 by omega, Lp41ShiftedPower.next _ _ (fun hh=>h (by omega)), Lp41ShiftedPower.next _ _ h]
  ring

theorem back2 (v:K) (m:ℤ) (h : 2 ≤ m) : v^m = v^(m+ -2)*v^2 := by
  simpa only [show (m+ -2)+2=m by omega] using (lp45AlgebraProofs_next2 v (m+ -2) (fun hn=> by omega))

theorem lp45AlgebraProofs_back1 (v:K) (m:ℤ) (h : 0 < m) : v^m = v^(m+ -1)*v := by
  simpa only [show (m+ -1)+1=m by omega] using (Lp41ShiftedPower.next v (m+ -1) (fun hn=>by omega))

end

end OSR.Toolkit
