import OSRExport.Discovery
import OSRTest.Discovery.Proofs
import OSRTest.Discovery.Proofs2
import OSRTest.Discovery.Elsewhere

/-!
# Name-based proof discovery: must-fail tests

`OSRExport.Discovery.discoverRow` (the exporter's discovery, `scripts/Export.lean`) on the
fixture rules of `OSRTest/Discovery/`: it accepts a correct proof and a documented
counterexample, and refuses

* a correctly named theorem with the wrong type;
* a correctly named and typed theorem outside the row's proofs module;
* a counterexample without a docstring, or with a blank one;
* a `Holds` theorem of a rule that is not v1;
* a layout row whose declaration has another identifier;
* a theorem named as "no interval is left out" that says less, or without a proof of the rule.

A rule that leaves out an interval over ℝ is accepted, and is not marked as leaving out none.
-/

namespace OSRTest.Discovery

open Lean Meta OSR OSRExport.Discovery

def row (id : String) (decl : Name) : Row :=
  { id, sec := "0", statedModule := `OSRTest.Discovery.Stated,
    proofsModule := `OSRTest.Discovery.Proofs, ruleDecl := `OSRTest.Discovery.Fix ++ decl,
    theorems := [] }

/-- Discovery of `r` fails with a message containing `needle`. -/
unsafe def mustFail (r : Row) (needle : String) : MetaM Unit := do
  let msg? ← try
      let _ ← discoverRow r
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  match msg? with
  | none => throwError "discovery accepted {r.id}"
  | some msg =>
    unless (msg.splitOn needle).length > 1 do
      throwError "discovery refused {r.id} for another reason: {msg}"

unsafe def tests : MetaM Unit := do
  -- Accepted: a proof and a documented counterexample.
  let d ← discoverRow (row "test.good" `good)
  unless d.found.size == 1 && (d.find? .holdsX false .real).isSome do
    throwError "test.good: expected one HoldsX proof, found {repr d.found}"
  let d ← discoverRow { row "test.good" `good with proofsModule := `OSRTest.Discovery.Proofs2 }
  unless d.found.size == 1 do
    throwError "test.good: a proof in an imported proofs module of the section was not accepted"
  let d ← discoverRow (row "test.bad" `bad)
  match d.find? .holdsX true .real with
  | some f =>
    unless f.finding == some "False for `a = 2`, `u = 1`: the result is off by a factor of `a`." do
      throwError "test.bad: finding {f.finding}"
  | none => throwError "test.bad: counterexample not found"
  -- What is left out over ℝ: no interval, or an interval.
  unless (← discoverRow (row "test.off_cut_thin" `offCutThin)).offCutThin do
    throwError "test.off_cut_thin: offCutThin_offCutThin_real not found"
  let d ← discoverRow (row "test.off_cut_half" `offCutHalf)
  unless d.found.size == 1 && !d.offCutThin do
    throwError "test.off_cut_half: expected one proof on part of the domain"
  -- Not applicable over ℝ: the counterexample there is not exported.
  unless (← discoverRow { row "test.no_common" `noCommon with
      noCommonDomain := [.real] }).found.isEmpty do
    throwError "test.no_common: a counterexample was exported"
  -- Refused.
  mustFail (row "test.no_common" `noCommon) "does not list the rule"
  mustFail { row "test.no_common_wrong" `noCommonWrong with noCommonDomain := [.real] }
    "expected exactly"
  mustFail { row "test.bad" `bad with noCommonDomain := [.real] } "does not exist"
  mustFail { row "test.good" `good with noCommonDomain := [.real] } "never both have a value"
  mustFail (row "test.off_cut_half_wrong" `offCutHalfWrong) "expected exactly"
  mustFail (row "test.off_cut_unproved" `offCutUnproved) "needs a HoldsFX proof"
  mustFail (row "test.wrong_type" `wrongType) "expected exactly"
  mustFail (row "test.wrong_module" `wrongModule) "is declared in OSRTest.Discovery.Elsewhere"
  mustFail (row "test.no_doc" `noDoc) "has no docstring"
  mustFail (row "test.empty_doc" `emptyDoc) "has no docstring"
  mustFail (row "test.vacuous" `vacuous) "not v1"
  mustFail (row "test.excluded" `excluded) "not v1"
  mustFail { row "test.good" `good with noInstance := [.real] } "no instance"
  mustFail (row "test.other_id" `good) "has the identifier test.good"
  mustFail { row "test.good" `good with theorems := [`OSRTest.Discovery.Fix.good_v3_real] }
    "not a proof name"

#eval tests

/-- The notes file: shared texts, literal texts, and its errors. -/
def notesOf (text : String) : Except String (List String) :=
  (parseNotes text).map (·.getD "r" [])

#guard (notesOf "# c\n=1\tshared\nr\t=1\town\n").toOption == some ["shared", "own"]
#guard (notesOf "r\t=1\n").toOption.isNone
#guard (notesOf "r\ta\nr\tb\n").toOption.isNone
#guard ((parseNotes "r\ta\n").bind (attachNotes #[])).toOption.isNone

/-- The no-instance file, and its errors. -/
def noInstanceOf (text : String) : Except String (List Domain) :=
  (parseNoInstance text).map (·.getD "r" [])

#guard (noInstanceOf "# c\nid\tdomain\treason\nr\treal\twhy\n").toOption == some [.real]
#guard (noInstanceOf "id\tdomain\treason\nr\treal\t\n").toOption.isNone
#guard (noInstanceOf "id\tdomain\treason\nr\tsurreal\twhy\n").toOption.isNone
#guard ((parseNoInstance "h\nr\treal\twhy\n").bind (attachNoInstance #[])).toOption.isNone

#guard ((parseNoInstance "h\nr\treal\twhy\n").bind (attachNoCommonDomain #[])).toOption.isNone
#guard ((parseNoInstance "h\ntest.good\tcomplex\twhy\n").bind
  (attachNoCommonDomain #[row "test.good" `good])).toOption.isNone

end OSRTest.Discovery
