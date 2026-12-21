module

public import OSR.Calculus

@[expose] public section

namespace OSR.Lp46AlgebraWitnesses

open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

macro "sampleDomain" : tactic => `(tactic| all_goals (repeat' constructor) <;> first | assumption | positivity | linarith | grind)

end OSR.Lp46AlgebraWitnesses
