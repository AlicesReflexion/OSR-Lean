import OSR.Rubi.C1.S1_1_1_1.Stated
import OSR.Rubi.C1.S1_1_1_2.Stated
import OSR.Rubi.C1.S1_1_3_1.Stated
import OSR.Rubi.C4.S4_1_2_1.Stated
import OSRExport.RuleIndex

/-!
# The rule index gives the result of the reference rewriter

For the rules of four sections, in two orders, with and without their conditions (without them a rule
applies to its own pattern), and for four integrals per rule: the pattern, the pattern with another bound
variable, and the pattern with integers for the other variables, different or equal ones.
-/

open Lean Meta OSR OSRExport

unsafe def rulesOf (modules : List Name) : MetaM (List Calculus.CRule) := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun out n info =>
    if info.type.isConstOf ``OSR.Calculus.CRule && !n.isInternal &&
      ((env.getModuleIdxFor? n).map fun i => modules.contains env.header.moduleNames[i.toNat]!) == some true
    then out.push n else out
  (names.qsort (·.toString < ·.toString)).toList.mapM (evalConst Calculus.CRule ·)

def seedsOf (r : Calculus.CRule) : List Calculus.CTerm :=
  let vars := r.body.vars.filter (· != r.x)
  let image (f : Nat → Int) : Subst := vars.zipIdx.map fun (v, i) => (v, .int (f i))
  [.integral r.x r.body, .integral "t" (r.body.subst [(r.x, .var "t")]),
   .integral r.x (r.body.subst (image fun i => i + 2)), .integral r.x (r.body.subst (image fun _ => 3)),
   .diff r.x r.body]

unsafe def compareAll : MetaM Unit := do
  let rules ← rulesOf [`OSR.Rubi.C1.S1_1_1_1.Stated, `OSR.Rubi.C1.S1_1_1_2.Stated,
    `OSR.Rubi.C1.S1_1_3_1.Stated, `OSR.Rubi.C4.S4_1_2_1.Stated]
  unless rules.length > 100 do throwError "too few rules: {rules.length}"
  let seeds := rules.flatMap seedsOf
  let free := rules.map ({ · with conditions := [] })
  for (order, least) in [(rules, 40), (rules.reverse, 40), (free, rules.length), (free.reverse, rules.length)] do
    let index := RuleIndex.ofRules order
    let mut hits : Nat := 0
    for t in seeds do
      let direct := Calculus.rewrite order t
      unless index.rewrite t == direct do throwError "the index differs from the rewriter on {repr t}"
      if direct.isSome then hits := hits + 1
    unless hits ≥ least do throwError "too few seeds with a rule: {hits}"

#eval compareAll
