module

public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! Tactic abbreviations shared by hand-written proofs. -/

open Lean.Parser.Tactic

/-- Split a domain goal and close its parts with the usual closing tactics. -/
macro "sampleDomain" : tactic => `(tactic| all_goals (repeat' constructor) <;> first | assumption | positivity | linarith | grind)

syntax "miscSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

syntax "trigSimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| trigSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

syntax "trinomialSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| trinomialSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

macro "solveDomain" : tactic =>
  `(tactic| first | solve_by_elim (maxDepth := 5) [mul_ne_zero, zpow_ne_zero, Or.inl, Or.inr, And.intro] | grind -ring)

/-- Common normalization steps, including rules whose casts are already in normal form. -/
macro "nextCast" : tactic => `(tactic| first | ring1 | (push_cast; ring1))
macro "nextBound" h:term : tactic => `(tactic|
  first | exact_mod_cast $h | (obtain hlt | heq := $h; exact_mod_cast le_of_lt hlt; exact_mod_cast le_of_eq heq.symm))
macro "nextNorm" loc:location : tactic => `(tactic| try norm_num [] $loc)
macro "nextSub" loc:location : tactic => `(tactic| try simp only [sub_eq_add_neg] $loc)
macro "nextTrig" loc:location : tactic => `(tactic|
  simp only [OSR.Fn.csc, OSR.Fn.sec, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div, div_eq_mul_inv] $loc)
macro "nextDom" : tactic => `(tactic|
  first | omega | (simp only [ne_eq, mul_eq_zero, not_or]; grind -ring (splits := 5)))
