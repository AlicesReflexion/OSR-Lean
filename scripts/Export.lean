import OSR.Generated.All
import OSRExport.Discovery
import OSRExport.StandardForm

/-!
# Export and audit

Run with `just export` (`scripts/export.py`), which sets:

* `OSR_OUT_DIR` — output directory;
* `OSR_SOURCE_DIGEST` — digest of the sources (see `scripts/source-digest.sh`);
* `OSR_EXPORT_CACHE` — unless `--full`: the cache request of the incremental
  export (see "Incremental export" below).

For every catalogue entry this script checks, in the elaborated environment:

1. the rule declaration evaluates to the catalogue's rule value;
2. the rule is well formed and uses only registered OpenMath symbols;
3. each listed proof is a theorem whose type is *exactly*
   `OSR.Rule.Holds <ruleDecl> <domain>`;
4. each proof depends only on the standard axioms
   `propext`, `Classical.choice`, `Quot.sound`.

For every profile of every rule set (`ruleSets`) it checks that the
termination theorem has type exactly `OSR.Terminates (<profileRules> p)
<weight>`, with the same axioms.

Per rule set `<name>` it writes `<name>.osr.json`, `<name>.report.json`,
`<name>.report.md` and `conformance/<name>.cases.json`; `registry.json` is
shared.

Any violation is an error and the export fails.  Kernel checking itself
happened when the modules were compiled; `just check` additionally replays the
modules with `leanchecker`.
-/

open Lean Meta OSR OSR.Export
open OSRExport.Discovery (standardAxioms)

/-- Read the pinned Mathlib revision from `lake-manifest.json`. -/
def mathlibRevision : IO String := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile "lake-manifest.json")
  let pkgs ← IO.ofExcept <| json.getObjValAs? (Array Json) "packages"
  for p in pkgs do
    if (p.getObjValAs? String "name").toOption == some "mathlib" then
      return ← IO.ofExcept <| p.getObjValAs? String "rev"
  throw <| IO.userError "mathlib not found in lake-manifest.json"

unsafe def evalRule (decl : Name) : MetaM Rule :=
  evalExpr Rule (mkConst ``OSR.Rule) (mkConst decl)

/-- Audit one proof of one rule. -/
unsafe def auditProof (e : CatalogEntry) (d : Domain) (thm : Name) : MetaM Verification := do
  let some info := (← getEnv).find? thm
    | throwError "{e.rule.id}: proof {thm} does not exist"
  unless info matches .thmInfo _ do
    throwError "{e.rule.id}: {thm} is not a theorem"
  let domainConst := match d with
    | .real => ``OSR.Domain.real
    | .complex => ``OSR.Domain.complex
    | .boolean => ``OSR.Domain.boolean
  let expected := mkApp2 (mkConst ``OSR.Rule.Holds) (mkConst e.ruleDecl) (mkConst domainConst)
  unless info.type == expected do
    throwError "{e.rule.id}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
  let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
  let forbidden := axioms.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "{e.rule.id}: {thm} depends on forbidden axioms {forbidden}"
  let assurance := Registry.mappingAssurance e.rule.symbols d
  return { domain := d, status := .proved, theoremName := some thm,
           statement := some s!"OSR.Rule.Holds {e.ruleDecl} {domainConst}",
           axioms, mappingAssurance := assurance, certified := assurance.certifiable }

/-- Audit one catalogue entry and return its verification records. -/
unsafe def auditEntry (e : CatalogEntry) : MetaM (List Verification) := do
  let r ← evalRule e.ruleDecl
  unless r == e.rule do
    throwError "{e.rule.id}: catalogue rule differs from declaration {e.ruleDecl}"
  let problems := e.rule.wellFormed
  unless problems.isEmpty do
    throwError "{e.rule.id}: ill-formed rule: {problems}"
  for s in e.rule.symbols do
    if (Registry.lookup s).isNone then
      throwError "{e.rule.id}: OpenMath symbol {s.uri} is not in the registry"
  let mut out := []
  for d in [Domain.real, Domain.complex] do
    match e.proofs.lookup d with
    | some thm => out := out ++ [← auditProof e d thm]
    | none =>
      let status := openStatus (e.unproved.contains d) (Registry.mappingAssurance e.rule.symbols d)
      out := out ++ [{ domain := d, status, theoremName := none, statement := none, axioms := [],
                       mappingAssurance := Registry.mappingAssurance e.rule.symbols d,
                       certified := false }]
  return out

/-- Check that an obligation names a theorem with the standard axioms. -/
def auditObligation (o : Obligation) : MetaM Unit := do
  let some info := (← getEnv).find? o.theoremName
    | throwError "registry: obligation {o.theoremName} does not exist"
  unless info matches .thmInfo _ do
    throwError "registry: obligation {o.theoremName} is not a theorem"
  let forbidden := (← collectAxioms o.theoremName).toList.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "registry: obligation {o.theoremName} depends on {forbidden}"

/-- Check the registry: unique entries, existing Lean constants and obligations. -/
def auditRegistry : MetaM Unit := do
  let env ← getEnv
  for e in Registry.entries do
    if (Registry.entries.filter (·.symbol == e.symbol)).length != 1 then
      throwError "registry: duplicate entry for {e.symbol.uri}"
    -- `osr1` holds this project's own symbols; its entries state their meaning, and there is no
    -- OpenMath dictionary to pin.
    if e.symbol.cd != "osr1" && (Registry.cds.find? (·.cd == e.symbol.cd)).isNone then
      throwError "registry: CD {e.symbol.cd} is not pinned"
    for i in e.interpretations do
      unless env.contains i.leanConst do
        throwError "registry: {i.leanConst} does not exist"
      i.obligations.forM auditObligation
      if i.assurance == .formallyRelated && i.obligations.isEmpty then
        throwError "registry: {e.symbol.uri} ({i.domain.key}) is formally_related without obligations"

/-- Count of verification records satisfying `p` in domain `d`. -/
def countIn (audited : List (CatalogEntry × List Verification)) (d : Domain)
    (p : Verification → Bool) : Nat :=
  (audited.filter fun (_, vs) => vs.any fun v => v.domain == d && p v).length

/-! ## Rule sets -/

/-- Everything the exporter needs to know about one rule set. -/
structure RuleSet where
  /-- File and identifier prefix, e.g. `trigonometry`. -/
  name : String
  title : String
  /-- The Lean module defining the rules. -/
  module : String
  catalog : List CatalogEntry
  profiles : List String
  /-- The `profileRules` declaration (its value must be `profileRules`). -/
  profileRulesDecl : Name
  profileRules : String → List Rule
  /-- Per profile: weight declaration and termination theorem. -/
  termination : List (String × Name × Name)
  /-- Inputs beyond the rule patterns: nested redexes, contexts and literals. -/
  extraSeeds : List (String × OSR.Expr)
  /-- v0.1 rules outside the fragment: legacy identifier and reason. -/
  notMigrated : List (String × String) := []

private def tv : OSR.Expr := .var "t"
private def uv : OSR.Expr := .var "u"
private def vv : OSR.Expr := .var "v"

def trigonometry : RuleSet where
  name := "trigonometry"
  title := "Trigonometry"
  module := "OSR.Trigonometry"
  catalog := Trigonometry.catalog
  profiles := Trigonometry.profiles
  profileRulesDecl := ``Trigonometry.profileRules
  profileRules := Trigonometry.profileRules
  termination := [
    ("default", ``Trigonometry.defaultWeight, ``Trigonometry.default_terminates),
    ("product_to_sum", ``Trigonometry.productToSumWeight,
      ``Trigonometry.productToSum_terminates),
    ("power_reduction", ``Trigonometry.powerReductionWeight,
      ``Trigonometry.powerReduction_terminates),
    ("sum_to_product", ``Trigonometry.sumToProductWeight,
      ``Trigonometry.sumToProduct_terminates)]
  extraSeeds := [
    ("nested.pythagorean_in_product",
      .app2 .mul (.int 2) (.app2 .add (.pow (.app1 .sin tv) (.int 2)) (.pow (.app1 .cos tv) (.int 2)))),
    ("nested.pythagorean_of_sum",
      .app2 .add (.pow (.app1 .sin (.app2 .add tv uv)) (.int 2))
        (.pow (.app1 .cos (.app2 .add tv uv)) (.int 2))),
    ("nested.sin_of_double_sum", .app1 .sin (.app2 .add (.app2 .mul (.int 2) tv) uv)),
    ("nested.tan_arctan_inside_sin", .app1 .sin (.app1 .tan (.app1 .arctan tv))),
    ("literal.cube_is_not_square",
      .app2 .add (.pow (.app1 .sin tv) (.int 3)) (.pow (.app1 .cos tv) (.int 3))),
    ("literal.three_is_not_two", .app1 .sin (.app2 .mul (.int 3) tv)),
    ("nonlinear.sin_add_sin_same", .app2 .add (.app1 .sin tv) (.app1 .sin tv)),
    ("normal.atom", tv)]

def algebra : RuleSet where
  name := "algebra"
  title := "Algebra"
  module := "OSR.Algebra"
  catalog := Algebra.catalog
  profiles := Algebra.profiles
  profileRulesDecl := ``Algebra.profileRules
  profileRules := Algebra.profileRules
  termination := [
    ("default", ``Algebra.defaultWeight, ``Algebra.default_terminates),
    ("factor_polynomials", ``Algebra.factorWeight, ``Algebra.factor_terminates)]
  extraSeeds := [
    ("nested.identities", .app2 .mul (.int 1) (.app2 .add tv (.app2 .mul uv (.int 0)))),
    ("nested.distribute_twice",
      .app2 .mul tv (.app2 .add uv (.app2 .mul vv (.app2 .add tv (.int 1))))),
    ("nested.factor_inside_sum",
      .app2 .add (.app2 .add (.app2 .mul tv uv) (.app2 .mul tv vv)) (.int 0)),
    ("conditional.ln_mul_not_applied", .app1 .ln (.app2 .mul tv uv)),
    ("conditional.exp_ln_not_applied", .app1 .exp (.app1 .ln tv)),
    ("literal.two_is_not_one", .app2 .mul tv (.int 2)),
    ("nonlinear.factor_needs_same_factor",
      .app2 .add (.app2 .mul tv uv) (.app2 .mul uv vv)),
    ("normal.atom", tv)]
  notMigrated := Algebra.notMigrated

def ruleSets : List RuleSet := [trigonometry, algebra]

/-- Separate metrics; deliberately no combined percentage. -/
def metricsJson (rs : RuleSet) (audited : List (CatalogEntry × List Verification)) : Json :=
  let perDomain (d : Domain) := Json.mkObj [
    ("proved", toJson (countIn audited d (·.status == .proved))),
    ("certified", toJson (countIn audited d (·.certified))),
    ("unproved", toJson (countIn audited d (·.status == .unproved))),
    ("counterexample", toJson (countIn audited d (·.status == .counterexample))),
    ("unsupported", toJson (countIn audited d (·.status == .unsupported))),
    ("blocked_by_mapping_assurance",
      toJson (countIn audited d fun v => v.status == .proved && !v.certified))]
  Json.mkObj [
    ("rules_migrated", toJson audited.length),
    ("rules_exported", toJson audited.length),
    ("rules_not_migrated", toJson rs.notMigrated.length),
    ("rules_with_findings", toJson (audited.filter (!·.1.findings.isEmpty)).length),
    ("real", perDomain .real),
    ("complex", perDomain .complex),
    ("julia_execution", Json.str "not measured by the exporter; see OpenSymbolicRules.jl test/test_osr_v1.jl")]

private def cell (vs : List Verification) (d : Domain) : String :=
  match vs.find? (·.domain == d) with
  | some v =>
    let c := if v.certified then "certified" else s!"not certified ({v.mappingAssurance.key} mapping)"
    if v.status == .proved then s!"proved, {c}" else v.status.key
  | none => "—"

/-- Human-readable verification report. -/
def reportMarkdown (rs : RuleSet) (b : BuildInfo)
    (audited : List (CatalogEntry × List Verification)) : String :=
  let header := s!"# {rs.title} verification report

Generated by `scripts/Export.lean`. Do not edit by hand.

- Lean toolchain: `{b.leanToolchain}`
- Mathlib revision: `{b.mathlibRevision}`
- Source digest: `sha256:{b.sourceDigest}`
- Accepted axioms: `propext`, `Classical.choice`, `Quot.sound`

A rule is *certified* in a domain when its theorem `Rule.Holds rule domain`
is proved with accepted axioms only **and** every OpenMath symbol it uses has
a `reviewed` or `formally_related` mapping in that domain.

## Metrics

| Metric | ℝ | ℂ |
|---|---|---|
| Rules migrated | {audited.length} | {audited.length} |
| Proved | {countIn audited .real (·.status == .proved)} | {countIn audited .complex (·.status == .proved)} |
| Certified | {countIn audited .real (·.certified)} | {countIn audited .complex (·.certified)} |
| Proved but blocked by mapping assurance | {countIn audited .real fun v => v.status == .proved && !v.certified} | {countIn audited .complex fun v => v.status == .proved && !v.certified} |
| Unproved | {countIn audited .real (·.status == .unproved)} | {countIn audited .complex (·.status == .unproved)} |
| Unsupported | {countIn audited .real (·.status == .unsupported)} | {countIn audited .complex (·.status == .unsupported)} |
| Counterexamples | {countIn audited .real (·.status == .counterexample)} | {countIn audited .complex (·.status == .counterexample)} |

Julia execution is tested separately (OpenSymbolicRules.jl, `test/test_osr_v1.jl`)
and is not part of these figures.

## Rules

| Rule | v0.1 identity | ℝ | ℂ | Real theorem |
|---|---|---|---|---|
"
  let rows := audited.map fun (e, vs) =>
    let thm := (vs.find? (·.domain == .real)).bind (·.theoremName) |>.map toString |>.getD "—"
    s!"| `{e.rule.id}` | `{e.rule.legacyId.getD "—"}` | {cell vs .real} | {cell vs .complex} | `{thm}` |"
  let findings := audited.filter (!·.1.findings.isEmpty) |>.map fun (e, _) =>
    s!"### `{e.rule.id}`\n\n" ++ String.intercalate "\n" (e.findings.map ("- " ++ ·))
  let notMigrated :=
    if rs.notMigrated.isEmpty then ""
    else "\n## Rules not migrated\n\n| v0.1 identity | Reason |\n|---|---|\n" ++
      String.intercalate "\n" (rs.notMigrated.map fun (id, why) => s!"| `{id}` | {why} |") ++ "\n"
  header ++ String.intercalate "\n" rows ++ "\n" ++ notMigrated ++ "\n## Findings\n\n" ++
    String.intercalate "\n\n" findings ++ "\n"

/-! ## Strategy analysis and conformance cases -/

/-- Step budget of the termination check and of the conformance cases. -/
def fuel : Nat := 64

/-- Seeds of the termination check: every catalogue pattern, plus the extra seeds. -/
def RuleSet.seeds (rs : RuleSet) : List (String × OSR.Expr) :=
  rs.catalog.map (fun e => (s!"pattern.{e.rule.id}", e.rule.lhs)) ++ rs.extraSeeds

/-- One normalization per profile and seed. -/
def RuleSet.runs (rs : RuleSet) : List (String × String × OSR.Expr × Normalization) :=
  rs.profiles.flatMap fun p =>
    rs.seeds.map fun (name, e) => (p, name, e, normalize (rs.profileRules p) fuel e)

/-- Check that a profile's termination theorem has type exactly
`OSR.Terminates (<profileRules> p) weight` and depends only on the standard
axioms.  Returns the JSON record. -/
def auditTermination (rs : RuleSet) (p : String) : MetaM Json := do
  let some (_, w, thm) := rs.termination.find? (·.1 == p)
    | throwError "{rs.name}: profile {p} has no termination proof"
  let some info := (← getEnv).find? thm
    | throwError "{rs.name}/{p}: termination proof {thm} does not exist"
  unless info matches .thmInfo _ do
    throwError "{rs.name}/{p}: {thm} is not a theorem"
  let expected := mkApp2 (mkConst ``OSR.Terminates)
    (mkApp (mkConst rs.profileRulesDecl) (mkStrLit p)) (mkConst w)
  unless info.type == expected do
    throwError "{rs.name}/{p}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
  let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
  let forbidden := axioms.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "{rs.name}/{p}: {thm} depends on forbidden axioms {forbidden}"
  return Json.mkObj [
    ("status", Json.str "proved"),
    ("theorem", Json.str thm.toString),
    ("statement", Json.str s!"OSR.Terminates ({rs.profileRulesDecl} \"{p}\") {w}"),
    ("weight", Json.str w.toString),
    ("axioms", Json.arr (axioms.map (Json.str ·.toString)).toArray)]

def strategyJson (rs : RuleSet) (termination : List (String × Json)) : Json :=
  Json.mkObj [
    ("engine", Json.str "OSR.normalize (reference rewriter, proved sound: OSR.normalize_sound)"),
    ("fuel", toJson fuel),
    ("seeds", toJson rs.seeds.length),
    ("profiles", Json.mkObj (rs.profiles.map fun p =>
      let runs := rs.runs.filter (·.1 == p)
      (p, Json.mkObj [
        ("rules", Json.arr ((rs.profileRules p).map (Json.str ·.id)).toArray),
        ("termination", (termination.lookup p).getD Json.null),
        ("terminates_on_seeds", toJson (runs.all (·.2.2.2.normal))),
        ("max_steps", toJson ((runs.map (·.2.2.2.trace.length)).foldl max 0))])))]

def conformanceJson (rs : RuleSet) (b : BuildInfo) : Json :=
  Json.mkObj [
    ("osr_format", Json.str formatVersion),
    ("suite", Json.str s!"{rs.name}.rewrite"),
    ("ruleset", Json.str s!"{rs.name}.osr.json"),
    ("source_digest", Json.str s!"sha256:{b.sourceDigest}"),
    ("semantics", Json.mkObj [
      ("domain", Json.str "real"),
      ("rules", Json.str "the rules of the profile, unconditional only, in priority order"),
      ("strategy", Json.str "outermost-leftmost: at each step, try the root (rules in order), then the arguments left to right; one rewrite per step"),
      ("matching", Json.str "syntactic; a pattern variable occurring twice matches equal subterms; integers compare by value; input OMV are constants"),
      ("fuel", toJson fuel),
      ("reference", Json.str "OSR.normalize in OpenSymbolicRules/Lean (OSR/Rewrite.lean)")]),
    ("cases", Json.arr (rs.runs.map fun (p, name, e, n) =>
      Json.mkObj [
        ("id", Json.str s!"{p}/{name}"),
        ("profile", Json.str p),
        ("input", e.toOMJson),
        ("expected", n.result.toOMJson),
        ("trace", Json.arr (n.trace.map Json.str).toArray),
        ("normal", toJson n.normal)]).toArray)]

def strategyMarkdown (rs : RuleSet) : String :=
  let rows := rs.profiles.map fun p =>
    let runs := rs.runs.filter (·.1 == p)
    let ok := runs.all (·.2.2.2.normal)
    let maxSteps := (runs.map (·.2.2.2.trace.length)).foldl max 0
    s!"| `{p}` | {(rs.profileRules p).length} | {if ok then "yes" else "**no**"} | {maxSteps} |"
  let proofRows := rs.termination.map fun (p, w, thm) => s!"| `{p}` | `{w}` | `{thm}` |"
  s!"## Strategy

Termination of every profile is proved: each profile has a weight, a strictly
monotone interpretation of the operators into ℕ, under which all its rules
decrease, so the reference rewriter (`OSR.normalize`, proved sound) reaches a
normal form within the weight of its input (`OSR.Terminates`).

| Profile | Weight | Theorem |
|---|---|---|
" ++ String.intercalate "\n" proofRows ++ s!"

Each profile is also run on {rs.seeds.length} seeds (every catalogue pattern plus
nested inputs) with a budget of {fuel} steps; these runs are the conformance
cases.

| Profile | Rules | Normal form on every seed | Max steps |
|---|---|---|---|
" ++ String.intercalate "\n" rows ++ "\n"

/-- Audit one rule set and write its rule set, report and conformance cases. -/
unsafe def exportRuleSet (outDir : String) (build : BuildInfo) (rs : RuleSet) : MetaM Nat := do
  let ids := rs.catalog.map (·.rule.id)
  unless ids.eraseDups.length == ids.length do
    throwError "duplicate rule identifiers in the {rs.title} catalogue"
  unless ids.all (·.startsWith s!"{rs.name}.") do
    throwError "{rs.title}: every rule identifier must start with {rs.name}."
  let stuck := rs.runs.filter (!·.2.2.2.normal)
  unless stuck.isEmpty do
    throwError "{rs.name}: profiles do not terminate within {fuel} steps: {stuck.map fun r => (r.1, r.2.1)}"
  let termination ← rs.profiles.mapM fun p => return (p, ← auditTermination rs p)
  let mut audited := []
  for e in rs.catalog do
    audited := audited ++ [(e, ← auditEntry e)]
  let doc := rulesetJson rs.name build rs.module audited
  IO.FS.writeFile (outDir ++ s!"/{rs.name}.osr.json") (doc.pretty ++ "\n")
  let report := Json.mkObj [
    ("osr_format", Json.str formatVersion),
    ("ruleset", Json.str rs.name),
    ("build", Json.mkObj [("lean_toolchain", Json.str build.leanToolchain),
      ("mathlib_revision", Json.str build.mathlibRevision),
      ("source_digest", Json.str s!"sha256:{build.sourceDigest}")]),
    ("metrics", metricsJson rs audited),
    ("not_migrated", Json.arr (rs.notMigrated.map fun (id, why) =>
      Json.mkObj [("legacy_id", Json.str id), ("reason", Json.str why)]).toArray),
    ("strategy", strategyJson rs termination)]
  IO.FS.writeFile (outDir ++ s!"/{rs.name}.report.json") (report.pretty ++ "\n")
  IO.FS.writeFile (outDir ++ s!"/{rs.name}.report.md")
    (reportMarkdown rs build audited ++ "\n" ++ strategyMarkdown rs)
  IO.FS.writeFile (outDir ++ s!"/conformance/{rs.name}.cases.json")
    ((conformanceJson rs build).pretty ++ "\n")
  return audited.length

/-! ## Logic: the Boolean rule set -/

private def jstr (s : String) : Json := Json.str s
private def jstrs (l : List String) : Json := Json.arr (l.map Json.str).toArray

unsafe def evalBRule (decl : Name) : MetaM Logic.BRule :=
  evalExpr Logic.BRule (mkConst ``OSR.Logic.BRule) (mkConst decl)

/-- Audit one Boolean rule: declaration, registry symbols, and a theorem of
type exactly `OSR.Logic.BRule.Holds <decl>` with the standard axioms. -/
unsafe def auditLogicEntry (e : Logic.LogicEntry) : MetaM Verification := do
  let r ← evalBRule e.ruleDecl
  unless r == e.rule do
    throwError "{e.rule.id}: catalogue rule differs from declaration {e.ruleDecl}"
  unless e.rule.rhs.vars.all (· ∈ e.rule.lhs.vars) do
    throwError "{e.rule.id}: replacement uses unbound variables"
  for s in e.rule.symbols do
    if (Registry.lookup s).isNone then
      throwError "{e.rule.id}: OpenMath symbol {s.uri} is not in the registry"
  let some info := (← getEnv).find? e.proof
    | throwError "{e.rule.id}: proof {e.proof} does not exist"
  unless info matches .thmInfo _ do
    throwError "{e.rule.id}: {e.proof} is not a theorem"
  let expected := mkApp (mkConst ``OSR.Logic.BRule.Holds) (mkConst e.ruleDecl)
  unless info.type == expected do
    throwError "{e.rule.id}: {e.proof} has type{indentExpr info.type}\nexpected{indentExpr expected}"
  let axioms := (← collectAxioms e.proof).toList.mergeSort (·.toString ≤ ·.toString)
  let forbidden := axioms.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "{e.rule.id}: {e.proof} depends on forbidden axioms {forbidden}"
  let assurance := Registry.mappingAssurance e.rule.symbols .boolean
  return { domain := .boolean, status := .proved, theoremName := some e.proof,
           statement := some s!"OSR.Logic.BRule.Holds {e.ruleDecl}", axioms,
           mappingAssurance := assurance, certified := assurance.certifiable }

def logicTermination : List (String × Name × Name) := [
  ("default", ``Logic.defaultWeight, ``Logic.default_terminates),
  ("to_cnf", ``Logic.cnfWeight, ``Logic.cnf_terminates),
  ("to_dnf", ``Logic.dnfWeight, ``Logic.dnf_terminates)]

def auditLogicTermination (p : String) : MetaM Json := do
  let some (_, w, thm) := logicTermination.find? (·.1 == p)
    | throwError "logic: profile {p} has no termination proof"
  let some info := (← getEnv).find? thm
    | throwError "logic/{p}: termination proof {thm} does not exist"
  let expected := mkApp2 (mkConst ``OSR.Logic.Terminates)
    (mkApp (mkConst ``Logic.profileRules) (mkStrLit p)) (mkConst w)
  unless info.type == expected do
    throwError "logic/{p}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
  let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
  unless (axioms.filter (· ∉ standardAxioms)).isEmpty do
    throwError "logic/{p}: {thm} depends on forbidden axioms"
  return Json.mkObj [
    ("status", jstr "proved"), ("theorem", jstr thm.toString),
    ("statement", jstr s!"OSR.Logic.Terminates (OSR.Logic.profileRules \"{p}\") {w}"),
    ("weight", jstr w.toString),
    ("axioms", Json.arr (axioms.map (jstr ·.toString)).toArray)]

private def logicP : Logic.BExpr := .var "p"
private def logicQ : Logic.BExpr := .var "q"
private def logicR : Logic.BExpr := .var "r"

def logicExtraSeeds : List (String × Logic.BExpr) := [
  ("nested.not_implies", .not (.bin .implies logicP logicQ)),
  ("nested.not_equivalent", .not (.bin .equivalent logicP logicQ)),
  ("nested.xor_self", .bin .xor logicP logicP),
  ("nested.nand_or", .bin .nand (.bin .or logicP logicQ) logicR),
  ("nested.or_and", .bin .or logicP (.bin .and logicQ logicR)),
  ("nested.and_or", .bin .and logicP (.bin .or logicQ logicR)),
  ("nonlinear.or_not_other", .bin .or logicP (.not logicQ)),
  ("quantifier.not_forall_body", .not (.all "y" (.bin .and (.var "y") logicQ))),
  ("quantifier.merge_forall", .bin .and (.all "y" (.bin .or (.var "y") logicP))
    (.all "y" (.bin .or (.var "y") logicQ))),
  ("quantifier.different_binders", .bin .and (.all "y" logicP) (.all "z" logicQ)),
  ("normal.atom", logicP)]

def logicSeeds : List (String × Logic.BExpr) :=
  Logic.catalog.map (fun e => (s!"pattern.{e.rule.id}", e.rule.lhs)) ++ logicExtraSeeds

def logicRuns : List (String × String × Logic.BExpr × Logic.BNormalization) :=
  Logic.profiles.flatMap fun p =>
    logicSeeds.map fun (name, e) => (p, name, e, Logic.normalize (Logic.profileRules p) fuel e)

def bruleJson (b : BuildInfo) (e : Logic.LogicEntry) (v : Verification) : Json :=
  let r := e.rule
  Json.mkObj ([
    ("id", jstr r.id),
    ("description", jstr r.description),
    ("variables", Json.arr (r.vars.map omv).toArray),
    ("pattern", r.lhs.toOMJson),
    ("replacement", r.rhs.toOMJson),
    ("conditions", Json.arr #[]),
    ("orientation", jstr "forward"),
    ("applicability", jstr "defined_pattern"),
    ("profiles", jstrs r.profiles),
    ("priority", toJson r.priority),
    ("symbols", jstrs (r.symbols.map OMSymbol.uri)),
    ("provenance", provenanceJson r.provenance),
    ("verification", Json.arr #[verificationJson b "OSR.Logic" v]),
    ("findings", jstrs e.findings)] ++
    (match r.legacyId with | some l => [("legacy_id", jstr l)] | none => []) ++
    (if r.independent.isEmpty then [] else
      [("independent", Json.arr (r.independent.map fun (v, x) =>
        Json.mkObj [("variable", jstr v), ("of", jstr x)]).toArray)]))

def logicRulesetJson (b : BuildInfo) (audited : List (Logic.LogicEntry × Verification)) : Json :=
  let syms := (((audited.map (·.1.rule.symbols)).flatten ++ [Domain.boolean.carrier]).eraseDups).filterMap Registry.lookup
  Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("ruleset", jstr "logic"),
    ("expression_encoding", Json.mkObj [
      ("standard", jstr "OpenMath 2.0 JSON encoding (2019 revision, section 3.3)"),
      ("cdbase", jstr OMSymbol.cdbase)]),
    ("build", Json.mkObj [
      ("generator", jstr "OpenSymbolicRules/Lean scripts/Export.lean"),
      ("lean_toolchain", jstr b.leanToolchain),
      ("mathlib_revision", jstr b.mathlibRevision),
      ("source_digest", jstr s!"sha256:{b.sourceDigest}")]),
    ("symbols", Json.arr (syms.map symbolJson).toArray),
    ("profiles", Json.mkObj (Logic.profiles.map fun p =>
      (p, Json.mkObj [("rules", jstrs ((Logic.profileRules p).map (·.id)))]))),
    ("rules", Json.arr (audited.map fun (e, v) => bruleJson b e v).toArray)]

unsafe def exportLogic (outDir : String) (build : BuildInfo) : MetaM Nat := do
  let ids := Logic.catalog.map (·.rule.id)
  unless ids.eraseDups.length == ids.length do
    throwError "duplicate rule identifiers in the Logic catalogue"
  let stuck := logicRuns.filter (!·.2.2.2.normal)
  unless stuck.isEmpty do
    throwError "logic: profiles do not terminate within {fuel} steps: {stuck.map fun r => (r.1, r.2.1)}"
  let termination ← Logic.profiles.mapM fun p => return (p, ← auditLogicTermination p)
  let mut audited := []
  for e in Logic.catalog do
    audited := audited ++ [(e, ← auditLogicEntry e)]
  IO.FS.writeFile (outDir ++ "/logic.osr.json") ((logicRulesetJson build audited).pretty ++ "\n")
  let proved := (audited.filter (·.2.status == .proved)).length
  let certified := (audited.filter (·.2.certified)).length
  let report := Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("ruleset", jstr "logic"),
    ("build", Json.mkObj [("lean_toolchain", jstr build.leanToolchain),
      ("mathlib_revision", jstr build.mathlibRevision),
      ("source_digest", jstr s!"sha256:{build.sourceDigest}")]),
    ("metrics", Json.mkObj [
      ("rules_migrated", toJson audited.length),
      ("rules_exported", toJson audited.length),
      ("rules_not_migrated", toJson Logic.notMigrated.length),
      ("rules_with_findings", toJson (audited.filter (!·.1.findings.isEmpty)).length),
      ("boolean", Json.mkObj [("proved", toJson proved), ("certified", toJson certified),
        ("unproved", toJson 0), ("counterexample", toJson 0), ("unsupported", toJson 0),
        ("blocked_by_mapping_assurance", toJson (proved - certified))]),
      ("julia_execution", jstr "not measured by the exporter; see OpenSymbolicRules.jl test/test_osr_v1.jl")]),
    ("not_migrated", Json.arr (Logic.notMigrated.map fun (id, why) =>
      Json.mkObj [("legacy_id", jstr id), ("reason", jstr why)]).toArray),
    ("strategy", Json.mkObj [
      ("engine", jstr "OSR.Logic.normalize (reference rewriter, proved sound: OSR.Logic.normalize_sound)"),
      ("fuel", toJson fuel),
      ("seeds", toJson logicSeeds.length),
      ("profiles", Json.mkObj (Logic.profiles.map fun p =>
        let runs := logicRuns.filter (·.1 == p)
        (p, Json.mkObj [
          ("rules", jstrs ((Logic.profileRules p).map (·.id))),
          ("termination", (termination.lookup p).getD Json.null),
          ("terminates_on_seeds", toJson (runs.all (·.2.2.2.normal))),
          ("max_steps", toJson ((runs.map (·.2.2.2.trace.length)).foldl max 0))])))])]
  IO.FS.writeFile (outDir ++ "/logic.report.json") (report.pretty ++ "\n")
  let rows := audited.map fun (e, v) =>
    s!"| `{e.rule.id}` | `{e.rule.legacyId.getD "—"}` | {if v.certified then "proved, certified" else v.status.key} | `{e.proof}` |"
  let nm := String.intercalate "\n" (Logic.notMigrated.map fun (id, why) => s!"| `{id}` | {why} |")
  let profRows := Logic.profiles.map fun p =>
    let runs := logicRuns.filter (·.1 == p)
    let w := (logicTermination.find? (·.1 == p)).map (·.2.1.toString) |>.getD "—"
    let t := (logicTermination.find? (·.1 == p)).map (·.2.2.toString) |>.getD "—"
    s!"| `{p}` | {(Logic.profileRules p).length} | `{w}` | `{t}` | {(runs.map (·.2.2.2.trace.length)).foldl max 0} |"
  let md := s!"# Logic verification report

Generated by `scripts/Export.lean`. Do not edit by hand.

- Lean toolchain: `{build.leanToolchain}`
- Mathlib revision: `{build.mathlibRevision}`
- Source digest: `sha256:{build.sourceDigest}`
- Accepted axioms: `propext`, `Classical.choice`, `Quot.sound`

Rules are interpreted in the Boolean domain (carrier `setname2#Boolean`, Lean
`Bool`).  A rule is *certified* when its theorem `OSR.Logic.BRule.Holds rule`
(both sides have the same truth value for every assignment) is proved with
accepted axioms only **and** every OpenMath symbol it uses has a `reviewed` or
`formally_related` mapping.

## Metrics

| Metric | 𝔹 |
|---|---|
| Rules migrated | {audited.length} |
| Proved | {proved} |
| Certified | {certified} |
| Rules not migrated | {Logic.notMigrated.length} |

## Rules

| Rule | v0.1 identity | 𝔹 | Theorem |
|---|---|---|---|
" ++ String.intercalate "\n" rows ++ s!"

## Rules not migrated

| v0.1 identity | Reason |
|---|---|
" ++ nm ++ s!"

## Strategy

Termination of every profile is proved with a weight (`OSR.Logic.BasicWeight`).
Each profile is also run on {logicSeeds.length} seeds with a budget of {fuel}
steps; these runs are the conformance cases.

| Profile | Rules | Weight | Theorem | Max steps |
|---|---|---|---|---|
" ++ String.intercalate "\n" profRows ++ "\n"
  IO.FS.writeFile (outDir ++ "/logic.report.md") md
  let cases := Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("suite", jstr "logic.rewrite"),
    ("ruleset", jstr "logic.osr.json"),
    ("source_digest", jstr s!"sha256:{build.sourceDigest}"),
    ("semantics", Json.mkObj [
      ("domain", jstr "boolean"),
      ("rules", jstr "the rules of the profile, unconditional only, in priority order"),
      ("strategy", jstr "outermost-leftmost: at each step, try the root (rules in order), then the arguments left to right; one rewrite per step"),
      ("matching", jstr "syntactic; a pattern variable occurring twice matches equal subterms; input OMV are constants"),
      ("fuel", toJson fuel),
      ("reference", jstr "OSR.Logic.normalize in OpenSymbolicRules/Lean (OSR/LogicCore.lean)")]),
    ("cases", Json.arr (logicRuns.map fun (p, name, e, n) =>
      Json.mkObj [
        ("id", jstr s!"{p}/{name}"),
        ("profile", jstr p),
        ("input", e.toOMJson),
        ("expected", n.result.toOMJson),
        ("trace", Json.arr (n.trace.map Json.str).toArray),
        ("normal", toJson n.normal)]).toArray)]
  IO.FS.writeFile (outDir ++ "/conformance/logic.cases.json") (cases.pretty ++ "\n")
  return audited.length

/-! ## Calculus -/

unsafe def evalCRule (decl : Name) : MetaM Calculus.CRule :=
  evalExpr Calculus.CRule (mkConst ``OSR.Calculus.CRule) (mkConst decl)

/-- Audit one calculus rule: declaration, well-formedness, registry symbols,
and for each listed domain a theorem of type exactly
`OSR.Calculus.CRule.Holds <decl> <domain>` with the standard axioms. -/
unsafe def auditCalcEntry (e : Calculus.CEntry) : MetaM (List Verification) := do
  let r ← evalCRule e.ruleDecl
  unless r == e.rule do
    throwError "{e.rule.id}: catalogue rule differs from declaration {e.ruleDecl}"
  unless e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst ||
      e.rule.shape == .antiderivShared || e.rule.wellFormed do
    throwError "{e.rule.id}: ill-formed calculus rule"
  unless e.rule.recOk do
    throwError "{e.rule.id}: ill-formed residual integrals"
  unless e.rule.offCutReal.isEmpty && e.rule.offCutComplex.isEmpty do
    throwError "{e.rule.id}: a v1 statement does not read branch cuts"
  unless e.rule.excluded.isEmpty do
    throwError "{e.rule.id}: a v1 statement does not read excluded points"
  unless e.rule.conditionsOk do
    throwError "{e.rule.id}: conditions mention the bound variable or a non-antiderivative rule has conditions"
  for s in e.rule.symbols do
    if (Registry.lookup s).isNone then
      throwError "{e.rule.id}: OpenMath symbol {s.uri} is not in the registry"
  let mut out := []
  for d in [Domain.real, Domain.complex] do
    let assurance := Registry.mappingAssurance e.rule.symbols d
    match e.proofs.lookup d with
    | some thm =>
      let some info := (← getEnv).find? thm
        | throwError "{e.rule.id}: proof {thm} does not exist"
      unless info matches .thmInfo _ do
        throwError "{e.rule.id}: {thm} is not a theorem"
      let domainConst := match d with
        | .real => ``OSR.Domain.real
        | .complex => ``OSR.Domain.complex
        | .boolean => ``OSR.Domain.boolean
      let expected := mkApp2 (mkConst ``OSR.Calculus.CRule.Holds) (mkConst e.ruleDecl)
        (mkConst domainConst)
      unless info.type == expected do
        throwError "{e.rule.id}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
      let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
      let forbidden := axioms.filter (· ∉ standardAxioms)
      unless forbidden.isEmpty do
        throwError "{e.rule.id}: {thm} depends on forbidden axioms {forbidden}"
      let v : Verification :=
        { domain := d, status := .proved, theoremName := some thm,
          statement := some s!"OSR.Calculus.CRule.Holds {e.ruleDecl} {domainConst}", axioms,
          mappingAssurance := assurance, certified := assurance.certifiable }
      out := out ++ [v]
    | none =>
      match e.counterexamples.lookup d with
      | some thm =>
        let some info := (← getEnv).find? thm
          | throwError "{e.rule.id}: counterexample {thm} does not exist"
        let domainConst := match d with
          | .real => ``OSR.Domain.real
          | .complex => ``OSR.Domain.complex
          | .boolean => ``OSR.Domain.boolean
        let expected := mkApp (mkConst ``Not) (mkApp2 (mkConst ``OSR.Calculus.CRule.Holds)
          (mkConst e.ruleDecl) (mkConst domainConst))
        unless info.type == expected do
          throwError "{e.rule.id}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
        let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
        unless (axioms.filter (· ∉ standardAxioms)).isEmpty do
          throwError "{e.rule.id}: {thm} depends on forbidden axioms"
        let v : Verification :=
          { domain := d, status := .counterexample, theoremName := some thm,
            statement := some s!"¬ OSR.Calculus.CRule.Holds {e.ruleDecl} {domainConst}", axioms,
            mappingAssurance := assurance, certified := false }
        out := out ++ [v]
      | none =>
        let status := openStatus (e.unproved.contains d) assurance
        let v : Verification :=
          { domain := d, status, theoremName := none, statement := none, axioms := [],
            mappingAssurance := assurance, certified := false }
        out := out ++ [v]
  return out

private def tvar : OSR.Expr := .var "t"

/-- Inputs: every rule pattern, the patterns with another bound variable, and
inputs no rule matches. -/
def calcSeeds : List (String × Calculus.CTerm) :=
  (Calculus.catalog.map fun e =>
    let r := e.rule
    (s!"pattern.{r.id}", match r.shape with
      | .deriv => Calculus.CTerm.diff r.x r.body
      | .limit => Calculus.CTerm.limit r.point r.x r.body
      | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
        Calculus.CTerm.integral r.x r.body)) ++
  (Calculus.catalog.map fun e =>
    let r := e.rule
    let σ : Subst := [(r.x, .var "t")]
    (s!"renamed.{r.id}", match r.shape with
      | .deriv => Calculus.CTerm.diff "t" (r.body.subst σ)
      | .limit => Calculus.CTerm.limit r.point "t" (r.body.subst σ)
      | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
        Calculus.CTerm.integral "t" (r.body.subst σ))) ++
  [("independent.constant_body", .diff "t" (.app1 .sin (.var "u"))),
   ("independent.limit_of_constant", .limit (.int 1) "t" (.app1 .sin (.var "u"))),
   ("independent.body_mentions_bound", .diff "t" (.app2 .mul tvar (.var "u"))),
   ("nomatch.sin_of_double", .diff "t" (.app1 .sin (.app2 .mul (.int 2) tvar))),
   ("nomatch.limit_at_one", .limit (.int 1) "t" (.app2 .div (.app1 .sin tvar) tvar)),
   ("nomatch.square", .diff "t" (.pow tvar (.int 2))),
   ("normal.lambda", .lam "t" (.app1 .cos tvar))]

/-- The seed of an Integration rule's pattern. -/
def patternSeed (e : Calculus.CEntry) : String × Calculus.CTerm :=
  (s!"pattern.{e.rule.id}", .integral e.rule.x e.rule.body)

/-- The seed of an Integration rule's pattern with the bound variable renamed to `t`. -/
def renamedSeed (e : Calculus.CEntry) : String × Calculus.CTerm :=
  (s!"renamed.{e.rule.id}", .integral "t" (e.rule.body.subst [(e.rule.x, .var "t")]))

/-- The seeds of the Integration set beyond the rule patterns. -/
def intExtraSeeds : List (String × Calculus.CTerm) :=
  [("independent.body_mentions_bound", .integral "t" tvar),
   ("independent.constant_of_other_variable", .integral "t" (.app1 .sin (.var "u"))),
   ("nomatch.derivative", .diff "t" (.var "u")),
   ("normal.lambda", .lam "t" (.app2 .mul (.var "u") tvar)),
   ("decided.power_cubic", .integral "t" (.pow tvar (.int 3))),
   ("decided.power_minus_two", .integral "t" (.pow tvar (.int (-2)))),
   ("decided.power_minus_one", .integral "t" (.pow tvar (.int (-1)))),
   ("decided.sin_log_literal", .integral "t" (.app1 .sin (.app2 .mul (.int 1)
     (.app2 .add (.int 0) (.app2 .mul (.int 1) (.app1 .ln (.app2 .mul (.int 1)
       (.pow tvar (.int 1))))))))),
   ("undecided.power_symbolic", .integral "t" (.pow tvar (.var "m")))]

/-- A rule set of calculus rules (`OSR.Calculus.CRule`). -/
structure CalcSet where
  /-- File and identifier prefix. -/
  name : String
  title : String
  catalog : List Calculus.CEntry
  notMigrated : List (String × String)
  seeds : List (String × Calculus.CTerm)
  /-- Report paragraph stating what the rules mean. -/
  statement : String
  /-- Report paragraph on the strategy, before the seed count. -/
  strategy : String

/-- The rules the reference engine applies: those proved over ℝ (the domain of
the conformance cases), in priority order. -/
def CalcSet.rules (cs : CalcSet) : List Calculus.CRule :=
  (cs.catalog.filter fun e => (e.proofs.lookup .real).isSome).map (·.rule)

def calculusSet : CalcSet where
  name := "calculus"
  title := "Calculus"
  catalog := Calculus.catalog
  notMigrated := Calculus.notMigrated
  seeds := calcSeeds
  statement := "A derivative rule `diff(λx. F) ⟶ λx. G` states that wherever `F` is defined
near `t`, `v ↦ F[x := v]` has derivative `G[x := t]` at `t` (`HasDerivAt`). A
limit rule `limit(a, both_sides, λx. F) ⟶ L` states `Tendsto` along `𝓝[≠] a`."
  strategy := "Rules apply at the root of a `diff` or `limit` term (their bodies are field
expressions, to which no calculus rule applies); the result of a rule is a
lambda or a value, so normalization takes at most one step
(`OSR.Calculus.rewrite_result`)."

def integrationSet : CalcSet where
  name := "integration"
  title := "Integration"
  -- discovered from `data/layout-v2.tsv` by `exportIntegration`
  catalog := []
  -- read from `data/not-migrated.tsv` by `exportIntegration`
  notMigrated := []
  seeds := []
  statement := "An antiderivative rule `int(λx. F) ⟶ λx. G` (`calculus1#int`) states that
wherever `F` is defined near `t`, `G` is defined near `t` and `v ↦ G[x := v]`
has derivative `F[x := t]` at `t` (`HasDerivAt`), for every assignment of the
metavariables satisfying the rule's conditions. A recursive rule
`int(λx. F) ⟶ λx. G[int(λx. H)(x)]` states that the residual integrands are
defined near `t` and that, for every choice of antiderivatives of them, the
result is an antiderivative of `F`. A rule with excluded points (the condition
`osr1#away_from_zeros(λx. e)`) claims this only at the `t` near which `e` is defined
and not `0`, and that the points it leaves out are isolated. Each entry identifies its source rule and records its real and complex status separately.
A source rule may have additional, explicitly identified strengthened variants.
The table below counts catalogue entries. The v0.1 manifest defines RUBI load order.
The reference rewriter applies a
conditional rule only when its substituted conditions are closed and decided
true by exact rational arithmetic (`OSR.Cond.decide?`), and does not apply
recursive rules."
  strategy := "Rules apply at the root of an `int` term (their bodies are field expressions,
to which no calculus rule applies); the result of a rule is a lambda, so
normalization takes at most one step (`OSR.Calculus.rewrite_result`)."

/-! ### Excluded points (`CRule.excluded`) -/

/-- The condition that carries an excluded expression `e`: `osr1#away_from_zeros(λx. e)`, "the rule
claims nothing where `e` is `0`".  It is exported as a condition, not as a field of its own, so that
a consumer that does not know it cannot decide it, and so does not apply the rule. -/
def awayFromZerosSymbol : OMSymbol := ⟨"osr1", "away_from_zeros"⟩

/-- The condition that carries an expression `e` of `CRule.offCutReal`:
`osr1#off_cut_real(λx. e)`, "over ℝ the rule claims nothing near points where `e` is not positive, or
undefined". -/
def offCutRealSymbol : OMSymbol := ⟨"osr1", "off_cut_real"⟩

/-- The same where the points left out are proved to contain no interval (`CRule.OffCutThinReal`).
They need not be isolated. -/
def offCutRealThinSymbol : OMSymbol := ⟨"osr1", "off_cut_real_thin"⟩

/-- The symbol of the real exclusions; `thin` if there is a proof that they contain no interval. -/
def offCutRealSymbolOf (thin : Bool) : OMSymbol := if thin then offCutRealThinSymbol else offCutRealSymbol

/-- The same for `CRule.offCutComplex`: "over ℂ the rule claims nothing near points where `e` is `0`,
a negative real number, or undefined". -/
def offCutComplexSymbol : OMSymbol := ⟨"osr1", "off_cut_complex"⟩

/-- The symbols of an exported rule: its own, `osr1#away_from_zeros` if it leaves out points, and
`osr1#off_cut_real` (or `osr1#off_cut_real_thin`) and `osr1#off_cut_complex` if it leaves out branch
cuts, and `interval1#integer_interval` for the range of a sum. -/
def exportedSymbols (r : Calculus.CRule) (thin : Bool) : List OMSymbol :=
  OSRExport.standardSymbols r.symbols ++ (if r.excluded.isEmpty then [] else [awayFromZerosSymbol]) ++
    (if r.offCutReal.isEmpty then [] else [offCutRealSymbolOf thin]) ++
    if r.offCutComplex.isEmpty then [] else [offCutComplexSymbol]

/-- The entry of a symbol in the symbol table of a calculus set.  A reader rejects the whole file
if a rule uses a symbol the table lacks, so `osr1#away_from_zeros` has an entry too. -/
def tableEntry? (s : OMSymbol) : Option SymbolEntry :=
  if s == awayFromZerosSymbol then
    some { symbol := s, arity := 1, interpretations := [],
           fragment := "a condition: the function argument is defined and not 0 near the point" }
  else if s == offCutRealSymbol then
    some { symbol := s, arity := 1, interpretations := [],
           fragment := "a condition on the use over the real numbers: near the point the function \
             argument is defined and positive" }
  else if s == offCutRealThinSymbol then
    some { symbol := s, arity := 1, interpretations := [],
           fragment := "a condition on the use over the real numbers: near the point the function \
             argument is defined and positive; the points left out contain no interval, but they can \
             have accumulation points" }
  else if s == offCutComplexSymbol then
    some { symbol := s, arity := 1, interpretations := [],
           fragment := "a condition on the use over the complex numbers: near the point the function \
             argument is defined and neither 0 nor a negative real number" }
  else if s == OSRExport.integerIntervalSymbol then
    some { symbol := s, arity := 2, interpretations := [],
           fragment := "the range of a sum: the integers k with a ≤ k ≤ b, as in the FMP of the CD; b may be a \
             rational number that is not an integer, and there is no such k if b < a" }
  else Registry.lookup s

def offCutJson (r : Calculus.CRule) (thin : Bool) : List Json :=
  let on (s : OMSymbol) (e : OSR.Expr) := Expr.omaJson s [(Calculus.lamOM r.x e).toJson]
  r.offCutReal.map (on (offCutRealSymbolOf thin)) ++ r.offCutComplex.map (on offCutComplexSymbol)

def awayJson (x : String) (e : OSR.Expr) : Json :=
  Expr.omaJson awayFromZerosSymbol [(Calculus.lamOM x e).toJson]

/-- An expression for people, `c + d x` (precedence: 0 sum, 1 product, 2 power, 3 atom). -/
partial def exprText (e : OSR.Expr) (prec : Nat := 0) : String :=
  let paren (p : Nat) (s : String) := if prec > p then s!"({s})" else s
  match e with
  | .var n => n
  | .int z => if z < 0 then paren 0 (toString z) else toString z
  | .const c => c.symbol.name
  | .app1 .neg a => paren 0 s!"-{exprText a 1}"
  | .app1 o a => s!"{o.symbol.name}({exprText a})"
  | .app2 .add a b => paren 0 s!"{exprText a} + {exprText b}"
  | .app2 .sub a b => paren 0 s!"{exprText a} - {exprText b 1}"
  | .app2 .mul a b => paren 1 s!"{exprText a 1} {exprText b 2}"
  | .app2 .div a b => paren 1 s!"{exprText a 1}/{exprText b 2}"
  | .app2 .root a b => s!"root({exprText a}, {exprText b})"
  | .pow a n => paren 2 s!"{exprText a 3}^{exprText n 3}"
  | .nil => ""
  | .cons a .nil => exprText a
  | .cons a as => s!"{exprText a}, {exprText as}"
  | .head s as => s!"{s.name}({exprText as})"
  | .fn f as => s!"{f}({exprText as})"
  | .bind s x bs as => s!"{s.name}({x} ↦ {exprText bs}; {exprText as})"

/-- The finding of a rule with excluded points.  `scripts/status_inventory.py` shows the part up to
the semicolon next to the rule. -/
def excludedFinding (r : Calculus.CRule) : List String :=
  if r.excluded.isEmpty then [] else
    let cs := " and ".intercalate (r.excluded.map fun e => s!"{exprText e} ≠ 0")
    [s!"excluded points: stated where {cs}; the rule claims nothing at the other points, and a proof \
      also shows that they are isolated."]

/-- The finding of a rule with branch cuts, for each domain in which it is proved.
`scripts/status_inventory.py` shows the part up to the semicolon next to the rule. -/
def offCutFinding (r : Calculus.CRule) (thin : Bool) : List String :=
  let re := " and ".intercalate (r.offCutReal.map fun e => s!"{exprText e} > 0")
  let co := " and ".intercalate (r.offCutComplex.map fun e =>
    s!"{exprText e} is not 0 or a negative real number")
  (if r.offCutReal.isEmpty then [] else
    [s!"branch cut over R: stated where {re}; the rule claims nothing at the other points, and " ++
      if thin then "a second theorem over ℝ shows that they contain no interval (they can have \
        accumulation points)."
      else "a proof over ℝ also shows that an interval is left whenever the integrand is defined on one."])
  ++ if r.offCutComplex.isEmpty then [] else
    [s!"branch cut over C: stated where {co}; the rule claims nothing at the other points, and a \
        proof over ℂ also shows that they contain no open region."]

def calcRuleJson (b : BuildInfo) (e : Calculus.CEntry) (vs : List Verification)
    (vjson : Verification → Json := verificationJson b "OSR.Calculus") (thin := false) : Json :=
  let r := e.rule
  Json.mkObj ([
    ("id", jstr r.id),
    ("description", jstr r.description),
    ("variables", Json.arr ((r.x :: (r.body.vars ++ r.point.vars ++
      r.result.vars.filter (· ∉ r.holes) ++ (r.integrals.map (·.2.vars)).flatten ++
        (r.substs.map (·.2.vars)).flatten)).eraseDups.map
      omv).toArray),
    ("pattern", OSRExport.standardForm r.patternOM.toJson),
    ("replacement", OSRExport.standardForm r.replacementOM.toJson),
    ("conditions", OSRExport.standardForm (Json.arr (r.conditions.map condJson ++
      r.excluded.map (awayJson r.x) ++ offCutJson r thin).toArray)),
    ("orientation", jstr "forward"),
    ("applicability", jstr "defined_pattern"),
    ("profiles", jstrs ["default"]),
    ("priority", toJson r.priority),
    ("symbols", jstrs ((exportedSymbols r thin).map OMSymbol.uri)),
    ("provenance", provenanceJson r.provenance),
    ("verification", Json.arr (vs.map vjson).toArray),
    ("findings", jstrs e.findings)] ++
    (match r.legacyId with | some l => [("legacy_id", jstr l)] | none => []) ++
    (if r.independent.isEmpty then [] else
      [("independent", Json.arr (r.independent.map fun c =>
        Json.mkObj [("variable", jstr c), ("of", jstr r.x)]).toArray)]))

/-- The counts of a calculus report, ℝ then ℂ: proved, certified, unproved, counterexample,
unsupported, and proved but blocked by mapping assurance.  An entry counts once per domain and
kind. -/
def calcCountsOf (vss : List (List Verification)) : Array Nat := Id.run do
  let kinds : List (Verification → Bool) := [(·.status == .proved), (·.certified),
    (·.status == .unproved), (·.status == .counterexample), (·.status == .unsupported),
    fun v => v.status == .proved && !v.certified]
  let mut out := #[]
  for d in [Domain.real, Domain.complex] do
    for p in kinds do
      out := out.push (vss.filter fun vs => vs.any fun v => v.domain == d && p v).length
  return out

/-- Elementwise sum of two count arrays. -/
def addCounts (a b : Array Nat) : Array Nat :=
  if a.isEmpty then b else (a.zip b).map fun (x, y) => x + y

/-- A rule's row in the report's table. -/
def calcRow (e : Calculus.CEntry) (vs : List Verification) : String :=
  let cell (d : Domain) : String :=
    match vs.find? (·.domain == d) with
    | some v => if v.status == .proved then
        (if v.certified then "proved, certified" else s!"proved, not certified ({v.mappingAssurance.key} mapping)")
      else v.status.key
    | none => "—"
  s!"| `{e.rule.id}` | `{e.rule.legacyId.getD "—"}` | {cell .real} | {cell .complex} |"

/-- A rule's findings in the report (for a rule with findings). -/
def calcFinding (e : Calculus.CEntry) : String :=
  s!"### `{e.rule.id}`\n\n" ++ String.intercalate "\n" (e.findings.map ("- " ++ ·))

/-- The rule set file of a calculus set, with `rules` as its rules. -/
def calcDocJson (cs : CalcSet) (build : BuildInfo) (ids : List String) (syms : List SymbolEntry)
    (rules : Array Json) : Json :=
  Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("ruleset", jstr cs.name),
    ("expression_encoding", Json.mkObj [
      ("standard", jstr "OpenMath 2.0 JSON encoding (2019 revision, section 3.3)"),
      ("cdbase", jstr OMSymbol.cdbase)]),
    ("build", Json.mkObj [
      ("generator", jstr "OpenSymbolicRules/Lean scripts/Export.lean"),
      ("lean_toolchain", jstr build.leanToolchain),
      ("mathlib_revision", jstr build.mathlibRevision),
      ("source_digest", jstr s!"sha256:{build.sourceDigest}")]),
    ("symbols", Json.arr (syms.map symbolJson).toArray),
    ("profiles", Json.mkObj [("default", Json.mkObj [("rules", jstrs ids)])]),
    ("rules", Json.arr rules)]

/-- The JSON report of a calculus set of `n` rules (`withFindings` of them with findings),
with the counts of `calcCountsOf` and `seeds` conformance cases. -/
def calcReportJson (cs : CalcSet) (build : BuildInfo) (n withFindings : Nat) (c : Array Nat)
    (seeds : Nat) : Json :=
  let dom (o : Nat) := Json.mkObj [
    ("proved", toJson (c.getD (o) 0)),
    ("certified", toJson (c.getD (o + 1) 0)),
    ("unproved", toJson (c.getD (o + 2) 0)),
    ("counterexample", toJson (c.getD (o + 3) 0)),
    ("unsupported", toJson (c.getD (o + 4) 0)),
    ("blocked_by_mapping_assurance", toJson (c.getD (o + 5) 0))]
  Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("ruleset", jstr cs.name),
    ("build", Json.mkObj [("lean_toolchain", jstr build.leanToolchain),
      ("mathlib_revision", jstr build.mathlibRevision),
      ("source_digest", jstr s!"sha256:{build.sourceDigest}")]),
    ("metrics", Json.mkObj [
      ("rules_migrated", toJson n),
      ("rules_exported", toJson n),
      ("rules_not_migrated", toJson cs.notMigrated.length),
      ("rules_with_findings", toJson withFindings),
      ("real", dom 0), ("complex", dom 6),
      ("julia_execution", jstr "not measured by the exporter; see OpenSymbolicRules.jl test/test_osr_v1.jl")]),
    ("not_migrated", Json.arr (cs.notMigrated.map fun (id, why) =>
      Json.mkObj [("legacy_id", jstr id), ("reason", jstr why)]).toArray),
    ("strategy", Json.mkObj [
      ("engine", jstr "OSR.Calculus.rewrite (root rewriting; proved sound: OSR.Calculus.apply?_sound)"),
      ("termination", Json.mkObj [("status", jstr "proved"),
        ("theorem", jstr "OSR.Calculus.rewrite_result"),
        ("statement", jstr "no rule applies to the result of a rule: normalization takes at most one step")]),
      ("seeds", toJson seeds)])]

/-- The Markdown report of a calculus set (`rows` from `calcRow`, `findings` from
`calcFinding`). -/
def calcReportMd (cs : CalcSet) (build : BuildInfo) (n : Nat) (c : Array Nat)
    (rows findings : List String) (seeds : Nat) : String :=
  let nm := String.intercalate "\n" (cs.notMigrated.map fun (id, why) => s!"| `{id}` | {why} |")
  s!"# {cs.title} verification report

Generated by `scripts/Export.lean`. Do not edit by hand.

- Lean toolchain: `{build.leanToolchain}`
- Mathlib revision: `{build.mathlibRevision}`
- Source digest: `sha256:{build.sourceDigest}`
- Accepted axioms: `propext`, `Classical.choice`, `Quot.sound`

{cs.statement}

## Metrics

| Metric | ℝ | ℂ |
|---|---|---|
| Rules migrated | {n} | {n} |
| Proved | {c.getD 0 0} | {c.getD 6 0} |
| Certified | {c.getD 1 0} | {c.getD 7 0} |
| Unproved | {c.getD 2 0} | {c.getD 8 0} |
| Counterexamples | {c.getD 3 0} | {c.getD 9 0} |
| Rules not migrated | {cs.notMigrated.length} | {cs.notMigrated.length} |

## Rules

| Rule | v0.1 identity | ℝ | ℂ |
|---|---|---|---|
" ++ String.intercalate "\n" rows ++ "

## Rules not migrated

| v0.1 identity | Reason |
|---|---|
" ++ nm ++ "

## Findings

" ++ String.intercalate "\n\n" findings ++ s!"

## Strategy

{cs.strategy} The {seeds} seeds below are the
conformance cases.
"

/-- A conformance case: the seed `t` and the result of the reference rewriter on it. -/
def calcCaseJson (name : String) (t : Calculus.CTerm) (res : Option (String × Calculus.CTerm)) :
    Json :=
  Json.mkObj [
    ("id", jstr s!"default/{name}"),
    ("profile", jstr "default"),
    ("input", OSRExport.standardForm t.toOM.toJson),
    ("expected", OSRExport.standardForm ((res.map (·.2)).getD t).toOM.toJson),
    ("trace", Json.arr ((res.map fun (id, _) => #[jstr id]).getD #[])),
    ("normal", toJson true)]

/-- The conformance file of a calculus set, with `cases` as its cases. -/
def calcCasesJson (cs : CalcSet) (build : BuildInfo) (cases : Array Json) : Json :=
  Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("suite", jstr s!"{cs.name}.rewrite"),
    ("ruleset", jstr s!"{cs.name}.osr.json"),
    ("source_digest", jstr s!"sha256:{build.sourceDigest}"),
    ("semantics", Json.mkObj [
      ("domain", jstr "real"),
      ("rules", jstr "the rules of the profile certified over the reals, in priority order"),
      ("strategy", jstr "outermost-leftmost: at each step, try the root (rules in order), then the arguments left to right; one rewrite per step"),
      ("matching", jstr "syntactic; a pattern's bound variable matches the input's bound variable; integers compare by value"),
      ("conditions", jstr "a conditional rule applies only when each of its conditions, with the match substituted, is closed (integers, +, -, *, /, unary minus, integer powers) and decided true by exact rational arithmetic; otherwise it is left alone"),
      ("fuel", toJson fuel),
      ("reference", jstr "OSR.Calculus.rewrite in OpenSymbolicRules/Lean (OSR/Calculus.lean)")]),
    ("cases", Json.arr cases)]

/-- Audit a calculus set and write its rule set, reports and conformance cases (all at once;
the incremental export of the Integration set is `exportIntegrationIncremental`). -/
unsafe def exportCalcSet (outDir : String) (build : BuildInfo) (cs : CalcSet) : MetaM Nat := do
  let ids := cs.catalog.map (·.rule.id)
  unless ids.eraseDups.length == ids.length do
    throwError "duplicate rule identifiers in the {cs.title} catalogue"
  let mut audited : Array (Calculus.CEntry × List Verification) := #[]
  for e in cs.catalog do
    audited := audited.push (e, ← withCurrHeartbeats (auditCalcEntry e))
  let syms := ((audited.toList.map (exportedSymbols ·.1.rule false)).flatten.eraseDups).filterMap tableEntry?
  let doc := calcDocJson cs build ids syms (audited.map fun (e, vs) => calcRuleJson build e vs)
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.osr.json") (doc.pretty ++ "\n")
  let c := calcCountsOf (audited.toList.map (·.2))
  let withFindings := (audited.filter (!·.1.findings.isEmpty)).size
  let report := calcReportJson cs build audited.size withFindings c cs.seeds.length
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.report.json") (report.pretty ++ "\n")
  let rows := audited.toList.map fun (e, vs) => calcRow e vs
  let findings := (audited.toList.filter (!·.1.findings.isEmpty)).map (calcFinding ·.1)
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.report.md")
    (calcReportMd cs build audited.size c rows findings cs.seeds.length)
  let rules := cs.rules
  let cases := cs.seeds.toArray.map fun (name, t) => calcCaseJson name t (Calculus.rewrite rules t)
  IO.FS.writeFile (outDir ++ s!"/conformance/{cs.name}.cases.json")
    ((calcCasesJson cs build cases).pretty ++ "\n")
  return audited.size

/-! ## Fractional powers (extension `fractional_powers/1`) -/

/-! ### From discovered proofs to entries and verification records

The Integration rules and their `fractional_powers/1` records come from `data/layout-v2.tsv`
and the theorems found by name (`OSRExport.Discovery`). -/

open OSRExport in
/-- The tag of a counterexample's finding: none for the v1 statement. -/
def findingTag : Discovery.Kind → String
  | .holds => ""
  | .holdsF => "fractional_powers/1: "
  | .holdsX => "core v2: "
  | .holdsFX => "core v2, fractional_powers/1: "

open OSRExport in
/-- The v1 entry of a discovered rule: its `Holds` proofs and counterexamples, and as findings
its notes (`data/rule-notes.tsv`) and the docstrings of all its counterexamples (tagged with their statement when not v1). -/
def entryOf (d : Discovery.Discovered) : Calculus.CEntry :=
  let pick (refuted : Bool) := d.found.toList.filterMap fun f =>
    if f.claim.kind == .holds && f.claim.refuted == refuted then some (f.claim.domain, f.thm)
    else none
  { rule := d.rule, ruleDecl := d.row.ruleDecl, proofs := pick false,
    counterexamples := pick true,
    findings := (excludedFinding d.rule ++ offCutFinding d.rule d.offCutThin ++ d.row.notes ++
      d.found.toList.filterMap fun f => f.finding.map (findingTag f.claim.kind ++ ·)).eraseDups }

/-! ### Symbol table entries of the heads

A reader rejects a rule set if a rule uses a symbol its table lacks, so the table lists the heads
(`OSR/Heads/`) next to the registry's symbols. -/

/-- The most arguments each symbol has in an OpenMath JSON object, added to `m`. -/
partial def addArities (m : Std.HashMap OMSymbol Nat) (j : Json) : Std.HashMap OMSymbol Nat :=
  let sym? (j : Json) : Option OMSymbol :=
    match j.getObjValAs? String "kind", j.getObjValAs? String "cd", j.getObjValAs? String "name" with
    | .ok "OMS", .ok cd, .ok name => some ⟨cd, name⟩
    | _, _, _ => none
  let add (m : Std.HashMap OMSymbol Nat) (s : OMSymbol) (n : Nat) := m.insert s (max n (m.getD s 0))
  match j with
  | .arr js => js.foldl addArities m
  | .obj fields =>
    match sym? j with
    | some s => add m s 0
    | none =>
      let m := match j.getObjVal? "applicant", j.getObjValAs? (Array Json) "arguments" with
        | .ok a, .ok args => match sym? a with
          | some s => add m s args.size
          | none => m
        | _, _ => m
      fields.foldl (fun m _ v => addArities m v) m
  | _ => m

/-- The declared heads (constants of type `HeadSem` in `OSR.Heads`) with their symbols. -/
def headDecls : MetaM (List (OMSymbol × Name)) := do
  let env ← getEnv
  let decls := env.constants.fold (init := []) fun ds n info =>
    if info.type.isConstOf ``HeadSem && (`OSR.Heads).isPrefixOf n then n :: ds else ds
  decls.filterMapM fun n => do
    let s ← whnf (mkApp (mkConst ``HeadSem.sym) (mkConst n))
    unless s.isAppOfArity ``OMSymbol.mk 2 do return none
    let .lit (.strVal cd) ← whnf (s.getArg! 0) | return none
    let .lit (.strVal name) ← whnf (s.getArg! 1) | return none
    return some (⟨cd, name⟩, n)

/-- Check the settled heads (`OSRExport/SettledHeads.lean`): each is a declared head with a meaning in
its domains, has one entry, and its obligations are theorems.  Every other head has an open question. -/
def auditSettledHeads : MetaM Unit := do
  let heads ← headDecls
  for h in OSRExport.settledHeads do
    if (OSRExport.settledHeads.filter (·.symbol == h.symbol)).length != 1 then
      throwError "settled heads: duplicate entry for {h.symbol.uri}"
    let some decl := heads.lookup h.symbol | throwError "settled heads: {h.symbol.uri} is not a head"
    for d in h.domains do
      let field := if d == .real then ``HeadSem.real else ``HeadSem.complex
      unless (← whnf (mkApp (mkConst field) (mkConst decl))).isAppOf ``Option.some do
        throwError "settled heads: {h.symbol.uri} has no meaning ({d.key})"
    h.obligations.forM auditObligation
  for (s, decl) in heads do
    for (d, field) in [(Domain.complex, ``HeadSem.complex), (.real, ``HeadSem.real)] do
      if (← whnf (mkApp (mkConst field) (mkConst decl))).isAppOf ``Option.some then
        if (OSRExport.settled? s d).isSome != (OSRExport.unresolved s d).isEmpty then
          throwError "settled heads: {s.uri} ({d.key}) needs an entry in `settledHeads` or an open \
            question, and not both"

/-- The table entry of a head: its declaration, its documentation as the definition, and in each
domain where it has a meaning the evidence for it (`OSRExport/SettledHeads.lean`), or the assurance
`provisional`. -/
def headEntry (s : OMSymbol) (decl : Name) (arity : Nat) : MetaM SymbolEntry := do
  let env ← getEnv
  let some mod := OSRExport.Discovery.moduleOf env decl | throwError "{decl} is not in a module"
  let doc := OSRExport.Discovery.strip ((← findDocString? env decl).getD "")
  let about := ((getModuleDoc? env mod).getD #[]).toList.map (OSRExport.Discovery.strip ·.doc)
  let text := "\n\n".intercalate ((doc :: about).filter (!·.isEmpty))
  if text.isEmpty then throwError "{decl}: a head needs a docstring; it is exported as its definition"
  let mut out := []
  for (dom, field) in [(Domain.complex, ``HeadSem.complex), (.real, ``HeadSem.real)] do
    let m ← whnf (mkApp (mkConst field) (mkConst decl))
    if m.isAppOf ``Option.some then
      let settled := OSRExport.settled? s dom
      out := { domain := dom, leanConst := decl,
               assurance := (settled.map (·.assurance)).getD .provisional,
               definedness := s!"the domain given in {decl} ({mod})",
               justification := match settled with
                 | some h => h.text ++ "\n\n" ++ text
                 | none => text,
               obligations := (settled.map (·.obligations)).getD [],
               unresolved := OSRExport.unresolved s dom } :: out
  return { symbol := s, arity,
           fragment := "a symbol with an OSR meaning of its own; the arity is the largest number \
             of arguments in this rule set", interpretations := out }

/-- The symbol table of the Integration set: an entry for each of `syms`.  A symbol that neither the
registry nor a head explains is an error. -/
def symbolTable (rules : List Calculus.CRule) (syms : List OMSymbol) : MetaM (List SymbolEntry) := do
  let heads ← headDecls
  let mut arities : Std.HashMap OMSymbol Nat := {}
  for r in rules do
    unless r.headSymbols.isEmpty do
      let j := Json.arr (#[r.patternOM.toJson, r.replacementOM.toJson] ++
        ((r.conditions.map condJson) ++ r.excluded.map (awayJson r.x) ++ offCutJson r false).toArray)
      let std := OSRExport.standardForm j
      unless OSRExport.ruleForm std == j do
        throwError "{r.id}: the exported form of a sum or a derivative does not give the rule back"
      arities := addArities arities std
  syms.mapM fun s => do
    if let some e := tableEntry? s then return e
    match heads.filter (·.1 == s) with
    | [(_, decl)] => headEntry s decl (arities.getD s 0)
    | [] => throwError "{s.uri} is used by a rule but is neither in the registry nor a head of OSR/Heads"
    | ds => throwError "{s.uri} is the symbol of several heads: {ds.map (·.2)}"

/-- The symbols of a rule that must be in the registry: all but its head symbols (core v2 heads
have their meaning in `OSR/Heads/`, not in the registry). -/
def registrySymbols (r : Calculus.CRule) : List OMSymbol :=
  let heads := r.headSymbols
  r.symbols.filter (!heads.contains ·)

/-- The checks of a rule's value (as `auditCalcEntry` does for the calculus set). -/
def checkIntRule (r : Calculus.CRule) : MetaM Unit := do
  unless r.shape == .antiderivRec || r.shape == .antiderivSubst ||
      r.shape == .antiderivShared || r.wellFormed do
    throwError "{r.id}: ill-formed calculus rule"
  unless r.recOk do
    throwError "{r.id}: ill-formed residual integrals"
  unless r.excludedOk do
    throwError "{r.id}: ill-formed excluded points"
  unless r.offCutOk do
    throwError "{r.id}: ill-formed branch cuts"
  unless r.conditionsOk do
    throwError "{r.id}: conditions mention the bound variable or a non-antiderivative rule has conditions"
  for s in registrySymbols r do
    if (Registry.lookup s).isNone then
      throwError "{r.id}: OpenMath symbol {s.uri} is not in the registry"

open OSRExport in
/-- The record of one found theorem. -/
def foundVerification (d : Discovery.Discovered) (f : Discovery.Found) (assurance : Assurance) :
    Verification :=
  { domain := f.claim.domain, status := if f.claim.refuted then .counterexample else .proved,
    theoremName := some f.thm, statement := some (Discovery.statementText d.row.ruleDecl f.claim),
    axioms := f.axioms, mappingAssurance := assurance,
    certified := !f.claim.refuted && assurance.certifiable }

open OSRExport in
/-- The Integration records of a discovered rule, per domain: the `Holds` and `HoldsX` proofs,
else their counterexamples, else an open status (`unsupported` where the rule has no
instance, or no point with a value of both sides). -/
def intVerifications (d : Discovery.Discovered) : List Verification :=
  [Domain.real, .complex].flatMap fun dom =>
    let assurance := d.assurance d.rule.symbols dom
    let mine := d.found.toList.filter fun f =>
      f.claim.domain == dom && (f.claim.kind == .holds || f.claim.kind == .holdsX)
    let proofs := mine.filter (!·.claim.refuted)
    let chosen := if proofs.isEmpty then mine else proofs
    if chosen.isEmpty then
      [{ domain := dom, theoremName := none,
         status := if (d.row.noInstance ++ d.row.noCommonDomain).contains dom then .unsupported
            else openStatus false assurance,
         statement := none, axioms := [], mappingAssurance := assurance, certified := false }]
    else chosen.map fun f => foundVerification d f assurance

open OSRExport in
/-- The `fractional_powers/1` record of a discovered rule (its `HoldsF` and `HoldsFX` proofs and
counterexamples), if it has any.  The mapping assurance is that of the rule's symbols other than
`arith1#power`, whose extension reading is related to CMP 1 by `real_pow_cmp1` and
`complex_pow_cmp1`. -/
def fracOf (d : Discovery.Discovered) : Option (FractionalPower.Entry × List Verification) :=
  let mine := d.found.toList.filter (·.claim.kind.fractional)
  if mine.isEmpty then none else
  let pick (refuted : Bool) := mine.filterMap fun f =>
    if f.claim.kind == .holdsF && f.claim.refuted == refuted then some (f.claim.domain, f.thm)
    else none
  let vs := [Domain.real, .complex].flatMap fun dom =>
    (mine.filter (·.claim.domain == dom)).map fun f =>
      foundVerification d f
        (d.assurance (d.rule.symbols.filter (· != powerSymbol)) dom)
  some ({ rule := d.rule, ruleDecl := d.row.ruleDecl, proofs := pick false,
          counterexamples := pick true }, vs)

/-- A verification of a core v2 statement (`HoldsX`, `HoldsFX`). -/
def isCoreV2 (v : Verification) : Bool :=
  match v.statement with
  | some s => (s.splitOn "CRule.HoldsX ").length > 1 || (s.splitOn "CRule.HoldsFX ").length > 1
  | none => false

/-- A verification record of a discovered theorem: its module is the theorem's, and a core v2
statement is marked `"semantics": "core_v2"`. -/
def discoveredVerificationJson (build : BuildInfo) (env : Environment) (v : Verification) : Json :=
  let module := match v.theoremName.bind (OSRExport.Discovery.moduleOf env) with
    | some m => toString m
    | none => "OSR.Calculus"
  let j := verificationJson build module v
  if isCoreV2 v then j.mergeObj (Json.mkObj [("semantics", jstr "core_v2")]) else j

/-- The extension's semantics, as exported. -/
def fractionalSemantics : Json := Json.mkObj [
  ("id", jstr FractionalPower.extensionId),
  ("extends", jstr formatVersion),
  ("symbol", jstr powerSymbol.uri),
  ("real", jstr "u^p is Real.rpow u p, defined where u > 0, or u ≠ 0 and p is an integer; where p is a closed expression with an integer value k, also as in v1 (k ≥ 0 or u ≠ 0)"),
  ("complex", jstr "u^p is the principal Complex.cpow u p, defined where u is in Complex.slitPlane, or u ≠ 0 and p is an integer; where p is a closed expression with an integer value k, also as in v1 (k ≥ 0 or u ≠ 0)"),
  ("other_symbols", jstr "as in v1"),
  ("statement", jstr "OSR.Calculus.CRule.HoldsF: the v1 statement of the rule's shape with OSR.FractionalPower.evalF and DefinedF in place of OSR.eval and OSR.Defined"),
  ("v1_records", jstr "unchanged; a record here is separate evidence for the same rule under the extension"),
  ("reference", jstr "OSR.FractionalPower in OpenSymbolicRules/Lean (OSR/FractionalPower/Semantics.lean)")]

/-- The counts of the extension's report, ℝ then ℂ: proved, counterexample, certified. -/
def fracCountsOf (vss : List (List Verification)) : Array Nat := Id.run do
  let kinds : List (Verification → Bool) :=
    [(·.status == .proved), (·.status == .counterexample), (·.certified)]
  let mut out := #[]
  for d in [Domain.real, Domain.complex] do
    for p in kinds do
      out := out.push (vss.filter fun vs => vs.any fun v => v.domain == d && p v).length
  return out

/-- A record as JSON; a verification's module is that of its theorem. -/
def fractionalRecordJson (build : BuildInfo) (env : Environment) (e : FractionalPower.Entry)
    (vs : List Verification) : Json :=
  let moduleOf (v : Verification) : String :=
    match v.theoremName.bind env.getModuleIdxFor? with
    | some i => toString (env.header.moduleNames[i.toNat]?.getD .anonymous)
    | none => "OSR.FractionalPower"
  Json.mkObj ([
    ("id", jstr e.rule.id),
    ("verification", Json.arr (vs.map fun v =>
      (let j := verificationJson build (moduleOf v) v
       if isCoreV2 v then j.mergeObj (Json.mkObj [("semantics", jstr "core_v2")]) else j).mergeObj
        (Json.mkObj [("extension", jstr FractionalPower.extensionId)])).toArray)] ++
    (match e.rule.legacyId with | some l => [("legacy_id", jstr l)] | none => []))

/-- A record's row in the extension's report. -/
def fractionalRow (e : FractionalPower.Entry) (vs : List Verification) : String :=
  let cell (d : Domain) : String :=
    match vs.find? (·.domain == d) with
    | some v => s!"`{(v.theoremName.map toString).getD "—"}`" ++
        (if v.status == .counterexample then " (counterexample)"
         else if v.certified then " (certified)"
         else s!" (not certified: {v.mappingAssurance.key} mapping)")
    | none => "—"
  s!"| `{e.rule.id}` | {cell .real} | {cell .complex} |"

/-- The extension's file of `n` records, with the counts of `fracCountsOf` and `records` as its
records. -/
def fractionalDocJson (build : BuildInfo) (n : Nat) (c : Array Nat) (records : Array Json) :
    Json :=
  let dom (o : Nat) := Json.mkObj [
    ("proved", toJson (c.getD (o) 0)),
    ("counterexample", toJson (c.getD (o + 1) 0)),
    ("certified", toJson (c.getD (o + 2) 0))]
  Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("extension", fractionalSemantics),
    ("ruleset", jstr "integration"),
    ("rules_file", jstr "integration.osr.json"),
    ("build", Json.mkObj [
      ("generator", jstr "OpenSymbolicRules/Lean scripts/Export.lean"),
      ("lean_toolchain", jstr build.leanToolchain),
      ("mathlib_revision", jstr build.mathlibRevision),
      ("source_digest", jstr s!"sha256:{build.sourceDigest}")]),
    ("metrics", Json.mkObj [("records", toJson n),
      ("real", dom 0), ("complex", dom 3)]),
    ("records", Json.arr records)]

/-- The extension's Markdown report (`rows` from `fractionalRow`). -/
def fractionalMd (build : BuildInfo) (n : Nat) (c : Array Nat) (rows : List String) : String :=
  s!"# Integration under `{FractionalPower.extensionId}`

Generated by `scripts/Export.lean`. Do not edit by hand.

- Lean toolchain: `{build.leanToolchain}`
- Mathlib revision: `{build.mathlibRevision}`
- Source digest: `sha256:{build.sourceDigest}`
- Accepted axioms: `propext`, `Classical.choice`, `Quot.sound`

The extension reads `arith1#power` at non-integer exponents: over ℝ as
`Real.rpow u p` where `u > 0`, over ℂ as the principal `Complex.cpow u p`
where `u` is off the cut; an integer exponent is the integer power of a
nonzero base, and a closed integer exponent keeps its v1 meaning. The v1
records in `integration.osr.json` are unchanged.

| Metric | ℝ | ℂ |
|---|---|---|
| Records | {n} | {n} |
| Proved | {c.getD 0 0} | {c.getD 3 0} |
| Counterexamples | {c.getD 1 0} | {c.getD 4 0} |
| Certified | {c.getD 2 0} | {c.getD 5 0} |

| Rule | ℝ | ℂ |
|---|---|---|
" ++ String.intercalate "\n" rows ++ "\n"

/-! ## Integration: discovery and the incremental export

The Integration set and the `fractional_powers/1` records are read from `data/layout-v2.tsv`
(`OSR_LAYOUT` overrides the path): one row per rule, with the module stating it
(`OSR.Rubi.C<ch>.S<sec>.Stated`), the only module its proofs may live in
(`OSR.Rubi.C<ch>.S<sec>.Proofs<k>`), and its declaration.  Proofs are found by name
(`OSRExport/Discovery.lean`); nothing lists them.  Rules are exported in the file's order.

A *section* is the set of rows with the same stated module.  `just export` (`scripts/export.py`)
runs this script with `OSR_EXPORT_CACHE` naming a request file; each section's audit and
rendered JSON is then cached.  `just export --full` runs it without, and every section is
audited anew (same code, same output).

A section's key is what its cached result depends on:

* the common part from `scripts/export.py`: a SHA-256 over this script,
  `OSRExport/Discovery.lean`, `scripts/export.py`, the toolchain, the dependency manifest, the
  digest's length, and the modules of the code whose results are cached (its engine set, with
  everything they import);
* the section's rows and their notes, as text;
* the key of its stated module and of each of its proofs modules (that module and everything it
  imports): the audit evaluates the rule declarations and follows their proofs to the axioms.
  A proofs module that does not exist yet is recorded as absent.

The checks that a cached result would miss are cheap and run on every row every time
(`OSRExport.Discovery.locateRow`): the rule's value and identifier, which candidate names exist,
that each is a theorem in the row's proofs module (a correctly named theorem anywhere else is an
error even if no key changed), the v1 restriction, and the counterexamples' docstrings.  They also
give the seeds, the rules of the reference rewriter, and the findings.

`scripts/export.py` computes the per-module hashes and keys from the compiled files and the
import graph it reads from the sources; this script keeps the key's text in the cache file, which
it compares exactly.  Before using the cache it checks the import graph against the
environment's, and that every OSR constant the cached code uses lies in a module of the
request's engine set.

Conformance cases are cached per pair of sections (the rules of one, the seeds of another), in
one file with the key of every section: `OSR.Calculus.rewrite` takes the first rule that
applies, so a seed's result is that of the first section with a matching rule, and a pair's
result is reused while both sections keep their keys.  Everything that spans sections
(identifiers, symbols, counts) is recomputed every time.

A cached text is the exact text `Json.pretty` writes for the element in the full file: an
element of an array that is the value of a top-level key starts at the same column, and
`Json.pretty`'s layout of it depends only on what follows it up to the next line break
(`,` for every element but the last).  Cached records carry a placeholder digest of the same
length as the real one, replaced when the files are assembled. `just determinism` compares the
two exports. -/

/-- A compiled OSR module, as `scripts/export.py` hashed it. -/
structure ModuleHashes where
  /-- SHA-256 of the module's compiled files (empty if it is not built). -/
  own : String
  /-- SHA-256 of the module's name, `own`, and the keys of its OSR imports. -/
  key : String
  /-- Its OSR imports, sorted. -/
  imports : Array String

/-- A cache request from `scripts/export.py`. -/
structure CacheRequest where
  dir : System.FilePath
  /-- The part of every key that does not depend on the section. -/
  common : String
  modules : Std.HashMap Name ModuleHashes
  /-- The OSR modules the cached code may use. -/
  engine : NameSet

def isOSRModule (m : Name) : Bool := m == `OSR || (`OSR).isPrefixOf m

def CacheRequest.read (path : String) : IO CacheRequest := do
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let get {α} [FromJson α] (j : Json) (k : String) : IO α := IO.ofExcept (j.getObjValAs? α k)
  let mut modules := {}
  for m in (← get (α := Array Json) j "modules") do
    modules := modules.insert (← get (α := String) m "module").toName
      { own := ← get m "own", key := ← get m "key", imports := ← get m "imports" }
  let engine := (← get (α := Array String) j "engine").foldl (fun s m => s.insert m.toName) {}
  return { dir := ← get (α := String) j "dir", common := ← get j "common", modules, engine }

/-- The request's import graph must be the environment's. -/
def checkGraph (env : Environment) (req : CacheRequest) : IO Unit := do
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless isOSRModule m do continue
    let imps := (env.header.moduleData[i]!.imports.toList.map (·.module)).filter isOSRModule
    let mine := (imps.map toString).eraseDups.toArray.qsort (· < ·)
    let some theirs := req.modules.get? m
      | throw <| IO.userError s!"incremental export: {m} is not in the import graph of scripts/export.py"
    unless mine == theirs.imports do
      throw <| IO.userError s!"incremental export: the imports of {m} differ from those scripts/export.py read ({mine} ≠ {theirs.imports})"

/-- The OSR modules of every constant that the constants `roots` use, through the values of
definitions (not proofs), skipping into nothing outside OSR and `OSRExport`. -/
partial def codeModules (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut mods : NameSet := {}
  let mut stack := roots
  repeat
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if seen.contains c then continue
      seen := seen.insert c
      let some info := env.find? c | continue
      if let some i := env.getModuleIdxFor? c then
        let m := env.header.moduleNames[i.toNat]!
        -- the exporter's own library is followed (its source is in the common key), not recorded
        unless isOSRModule m || (`OSRExport).isPrefixOf m do continue
        if isOSRModule m then mods := mods.insert m
      let vals := match info with
        | .defnInfo d => [d.value]
        | .opaqueInfo o => [o.value]
        | _ => []
      for e in info.type :: vals do
        stack := e.getUsedConstants.toList ++ stack
  return mods

/-- The cache key of a section (see above). -/
def sectionKey (req : CacheRequest) (stated : Name) (rows : Array OSRExport.Discovery.Row) :
    MetaM String := do
  let mut lines := #[req.common, s!"section {stated}"]
  for r in rows do
    lines := lines.push s!"row {r.id} {r.sec} {r.statedModule} {r.proofsModule} {r.ruleDecl} {r.theorems}"
    lines := lines ++ (r.notes.map ("note " ++ ·)).toArray
    lines := lines ++ (r.noInstance.map ("no instance " ++ ·.key)).toArray
    lines := lines ++ (r.noCommonDomain.map ("no common domain " ++ ·.key)).toArray
  let mods := ((rows.toList.map (·.proofsModule)).eraseDups.toArray.qsort
    (·.toString < ·.toString))
  for m in #[stated] ++ mods do
    match req.modules.get? m with
    | some h =>
      if h.own.isEmpty then throwError "incremental export: {m} is not built"
      lines := lines.push s!"module {m} {h.key}"
    | none => lines := lines.push s!"absent {m}"
  return "\n".intercalate lines.toList

/-! ### Rendering one element exactly as `Json.pretty` does in the full file -/

/-- What follows an element up to the next line break: `,` (any element but the last), `],`
(the last element of a key's array followed by another key), `]}` (the last element of the
last key's array). -/
inductive Trail where
  | comma | closeComma | closeEnd

/-- Padding long enough that an array holding it never fits on one line. -/
def padA : String := "".pushn 'A' 96
def padB : String := "".pushn 'B' 96

/-- A head without arguments (`nums1#i`) in the standard encoding of a constant: the symbol itself,
not an application to no arguments. -/
partial def constantHeads : Json → Json
  | .arr a => .arr (a.map constantHeads)
  | j@(.obj o) =>
    let applicant := j.getObjValD "applicant"
    if j.getObjValD "kind" == Json.str "OMA" && applicant.getObjValD "kind" == Json.str "OMS" &&
        (j.getObjValD "arguments").getArr?.toOption == some #[] then applicant
    else Json.mkObj (o.toList.map fun (k, v) => (k, constantHeads v))
  | j => j

/-- `j` as `Json.pretty` lays it out as an element of the array of a top-level key, followed by
`t`.  (Elements of such an array start at column 2.) -/
def renderElement (j : Json) (t : Trail) : Except String String :=
  let j := constantHeads j
  let (w, pre, suf) := match t with
    | .comma => (Json.mkObj [("k", Json.arr #[j, Json.str padA])],
        "{\"k\":\n [", ",\n  \"" ++ padA ++ "\"]}")
    | .closeComma => (Json.mkObj [("k", Json.arr #[Json.str padA, j]), ("a", Json.null)],
        "{\"k\":\n [\"" ++ padA ++ "\",\n  ", "],\n \"a\": null}")
    | .closeEnd => (Json.mkObj [("k", Json.arr #[Json.str padA, j])],
        "{\"k\":\n [\"" ++ padA ++ "\",\n  ", "]}")
  let s := w.pretty
  if s.startsWith pre && s.endsWith suf then
    .ok ((s.toRawSubstring.drop pre.length).dropRight suf.length).toString
  else .error s!"renderElement: unexpected layout:\n{s}"

def liftRender (r : Except String String) : MetaM String :=
  match r with
  | .ok s => pure s
  | .error m => throwError m

/-- The array of the top-level key whose value is `[padA, padB]` in `docText`, replaced by
`elements` (rendered by `renderElement`). -/
def spliceArray (docText : String) (elements : Array String) : MetaM String := do
  let ph := "\"" ++ padA ++ "\",\n  \"" ++ padB ++ "\""
  match docText.splitOn ph with
  | [before, after] => return before ++ ",\n  ".intercalate elements.toList ++ after
  | _ => throwError "spliceArray: the placeholder array is not in the document exactly once"

def placeholderArray : Array Json := #[Json.str padA, Json.str padB]

/-- `s.replace pat rep`, in time linear in `s` (`String.replace` takes about a second per
megabyte here). -/
def replaceAll (s pat rep : String) : String := rep.intercalate (s.splitOn pat)

/-- A digest placeholder as long as `digest`. -/
def digestPlaceholder (digest : String) : String := "".pushn '~' digest.length

/-! ### The cache files: fields separated by NUL (which no JSON text and no report row holds) -/

def readFields (path : System.FilePath) : IO (Option (Array String)) := do
  if ← path.pathExists then
    return some ((← IO.FS.readFile path).splitOn "\x00").toArray
  return none

/-- Write the fields atomically; skipped if a field holds NUL. -/
def writeFields (path : System.FilePath) (fields : Array String) : IO Unit := do
  if fields.any (·.contains '\x00') then return
  let tmp := path.addExtension "tmp"
  IO.FS.writeFile tmp ("\x00".intercalate fields.toList)
  IO.FS.rename tmp path

/-- A section of the Integration set, audited and rendered. -/
structure IntFrag where
  counts : Array Nat
  symbols : List OMSymbol
  /-- Each rule as an element followed by a comma. -/
  rules : Array String
  /-- The last rule as the last element. -/
  lastRule : String
  rows : Array String
  /-- The cases of the pattern seeds, then of the renamed seeds, as if no rule applied. -/
  cases : Array String
  deriving Inhabited

def IntFrag.toFields (f : IntFrag) : Array String :=
  let hdr := Json.mkObj [("n", toJson f.rules.size), ("counts", toJson f.counts),
    ("symbols", Json.arr (f.symbols.map fun s => Json.arr #[jstr s.cd, jstr s.name]).toArray)]
  #[hdr.compress] ++ f.rules ++ #[f.lastRule] ++ f.rows ++ f.cases

def IntFrag.ofFields (fs : Array String) : Option IntFrag := do
  let hdr ← (Json.parse fs[0]!).toOption
  let n ← (hdr.getObjValAs? Nat "n").toOption
  guard (fs.size == 2 + 4 * n)
  let counts ← (hdr.getObjValAs? (Array Nat) "counts").toOption
  let syms ← (hdr.getObjValAs? (Array (Array String)) "symbols").toOption
  let symbols ← syms.toList.mapM fun s => if s.size == 2 then some ⟨s[0]!, s[1]!⟩ else none
  return { counts, symbols, rules := fs.extract 1 (1 + n), lastRule := fs[1 + n]!,
           rows := fs.extract (2 + n) (2 + 2 * n), cases := fs.extract (2 + 2 * n) (2 + 4 * n) }

/-- The seeds of a section: its pattern seeds, then its renamed seeds. -/
def sectionSeeds (entries : List Calculus.CEntry) : Array (String × Calculus.CTerm) :=
  (entries.map patternSeed ++ entries.map renamedSeed).toArray

/-- The rules of a section the reference rewriter applies (`CalcSet.rules`). -/
def sectionRules (entries : List Calculus.CEntry) : List Calculus.CRule :=
  (entries.filter fun e => (e.proofs.lookup .real).isSome).map (·.rule)

/-- Audit and render one section of the Integration set; `thin` has the identifiers of the rules whose real
exclusions are proved to contain no interval. -/
unsafe def computeIntFrag (build : BuildInfo) (env : Environment)
    (audited : Array (Calculus.CEntry × List Verification)) (thin : List String) : MetaM IntFrag := do
  let js := audited.map fun (e, vs) => calcRuleJson build e vs (discoveredVerificationJson build env)
    (thin.contains e.rule.id)
  let rules ← js.mapM fun j => liftRender (renderElement j .comma)
  let lastRule ← match js.back? with
    | some j => liftRender (renderElement j .closeComma)
    | none => pure ""
  let cases ← (sectionSeeds (audited.toList.map (·.1))).mapM fun (name, t) =>
    liftRender (renderElement (calcCaseJson name t none) .comma)
  return { counts := calcCountsOf (audited.toList.map (·.2)),
           symbols := (audited.toList.map fun (e, _) =>
             exportedSymbols e.rule (thin.contains e.rule.id)).flatten.eraseDups,
           rules, lastRule, rows := audited.map fun (e, vs) => calcRow e vs, cases }

/-- The seeds (by index) to which one of `rules` applies, with their rendered cases. -/
unsafe def computePairCases (rules : List Calculus.CRule) (seeds : Array (String × Calculus.CTerm)) :
    MetaM (Array (Nat × String)) := do
  let mut out := #[]
  for h : i in [0:seeds.size] do
    let (name, t) := seeds[i]
    if let some res := Calculus.rewrite rules t then
      out := out.push (i, ← liftRender (renderElement (calcCaseJson name t (some res)) .comma))
  return out

/-- A section of the fractional-power records, audited (except for the v1 check) and rendered. -/
structure FracFrag where
  counts : Array Nat
  records : Array String
  lastRecord : String
  rows : Array String
  deriving Inhabited

def FracFrag.toFields (f : FracFrag) : Array String :=
  #[(Json.mkObj [("n", toJson f.records.size), ("counts", toJson f.counts)]).compress] ++
    f.records ++ #[f.lastRecord] ++ f.rows

def FracFrag.ofFields (fs : Array String) : Option FracFrag := do
  let hdr ← (Json.parse fs[0]!).toOption
  let n ← (hdr.getObjValAs? Nat "n").toOption
  guard (fs.size == 2 + 2 * n)
  let counts ← (hdr.getObjValAs? (Array Nat) "counts").toOption
  return { counts, records := fs.extract 1 (1 + n), lastRecord := fs[1 + n]!,
           rows := fs.extract (2 + n) (2 + 2 * n) }

unsafe def computeFracFrag (build : BuildInfo) (env : Environment)
    (audited : Array (FractionalPower.Entry × List Verification)) : MetaM FracFrag := do
  let js := audited.map fun (e, vs) => fractionalRecordJson build env e vs
  let records ← js.mapM fun j => liftRender (renderElement j .comma)
  let lastRecord ← match js.back? with
    | some j => liftRender (renderElement j .closeComma)
    | none => pure ""
  return { counts := fracCountsOf (audited.toList.map (·.2)), records, lastRecord,
           rows := audited.map fun (e, vs) => fractionalRow e vs }

/-- A section, audited and rendered: its Integration rules and its fractional-power records. -/
structure SecFrag where
  int : IntFrag
  frac : FracFrag
  deriving Inhabited

def SecFrag.toFields (f : SecFrag) : Array String :=
  let i := f.int.toFields
  #[toString i.size] ++ i ++ f.frac.toFields

def SecFrag.ofFields (fs : Array String) : Option SecFrag := do
  let n ← fs[0]!.toNat?
  guard (fs.size ≥ n + 2)
  return { int := ← IntFrag.ofFields (fs.extract 1 (1 + n)),
           frac := ← FracFrag.ofFields (fs.extract (1 + n) fs.size) }

/-- Discover, audit and render one section. -/
unsafe def computeSection (build : BuildInfo) (rows : Array OSRExport.Discovery.Row) :
    MetaM SecFrag := do
  let mut ints := #[]
  let mut fracs := #[]
  let mut thin := []
  for row in rows do
    let d ← withCurrHeartbeats (OSRExport.Discovery.discoverRow row)
    checkIntRule d.rule
    ints := ints.push (entryOf d, intVerifications d)
    if d.offCutThin then thin := d.rule.id :: thin
    if let some f := fracOf d then fracs := fracs.push f
  let env ← getEnv
  return { int := ← computeIntFrag build env ints thin, frac := ← computeFracFrag build env fracs }

/-- The functions whose results are cached: every OSR module they use must be in the engine set. -/
def cachedCode : List Name :=
  [``computeSection, ``computePairCases, ``renderElement, ``SecFrag.toFields,
   ``SecFrag.ofFields, ``sectionSeeds, ``sectionRules]

/-- Counts of cache use, for the log. -/
structure CacheStats where
  hits : Nat := 0
  misses : Nat := 0

/-- The cache file of the section `c` (prefixed `pre`). -/
def cacheFile (req : CacheRequest) (pre : String) (c : Name) : System.FilePath :=
  req.dir / (pre ++ "-" ++
    c.toString.map fun ch => if ch.isAlphanum || ch == '.' || ch == '_' then ch else '-')

/-- Load the fields of the section `c` from its cache file (prefixed `pre`) if the file holds
`key`, or compute them and store them with `key`. -/
def cached {α} (req : CacheRequest) (pre : String) (c : Name) (key : String) (stats : CacheStats)
    (ofFields : Array String → Option α) (toFields : α → Array String) (compute : MetaM α) :
    MetaM (α × CacheStats) := do
  let path := cacheFile req pre c
  if let some fs ← readFields path then
    if fs.size > 1 && fs[0]! == key then
      if let some a := ofFields (fs.extract 1 fs.size) then
        return (a, { stats with hits := stats.hits + 1 })
  let a ← compute
  writeFields path (#[key] ++ toFields a)
  return (a, { stats with misses := stats.misses + 1 })

/-- Remove the cache files prefixed `pre` other than those of `used`. -/
def pruneCache (req : CacheRequest) (pre : String) (used : Array Name) : IO Unit := do
  let keep := used.foldl (fun (s : Std.HashSet String) c =>
    s.insert ((cacheFile req pre c).fileName.getD "")) {}
  for e in ← req.dir.readDir do
    if e.fileName.startsWith (pre ++ "-") && !keep.contains e.fileName then
      IO.FS.removeFile e.path

/-- The cached conformance cases of pairs of sections (`pairs` in the cache directory): the key
of each section when they were computed, and for each pair (the section of the rules, the
section of the seeds) the seeds, by index, to which one of the rules applies, with their
rendered cases.  A pair of sections with both keys that is not in `hits` has no such seed. -/
structure PairCache where
  keys : Std.HashMap String String := {}
  hits : Std.HashMap (String × String) (Array (Nat × String)) := {}

def PairCache.read (path : System.FilePath) : IO PairCache := do
  let some fs ← readFields path | return {}
  let parsed : Option PairCache := do
    let hdr ← (Json.parse fs[0]!).toOption
    let secs ← (hdr.getObjValAs? (Array (Array String)) "sections").toOption
    let hits ← (hdr.getObjValAs? (Array (Array Nat)) "hits").toOption
    guard (fs.size == hits.size + 1 && secs.all (·.size == 2) && hits.all (·.size == 3))
    let mut out : PairCache := { keys := secs.foldl (fun m s => m.insert s[0]! s[1]!) {} }
    for h : j in [0:hits.size] do
      let key := ((← secs[hits[j][0]!]?)[0]!, (← secs[hits[j][1]!]?)[0]!)
      out := { out with hits := out.hits.insert key ((out.hits.getD key #[]).push (hits[j][2]!, fs[j + 1]!)) }
    return out
  return parsed.getD {}

/-- Write the pair cache: the sections with their keys, and the hits (section of the rules,
section of the seeds, seed index, rendered case). -/
def PairCache.write (path : System.FilePath) (secs : Array (String × String))
    (hits : Array (Nat × Nat × Nat × String)) : IO Unit :=
  let hdr := Json.mkObj [("sections", toJson (secs.map fun (n, k) => #[n, k])),
    ("hits", toJson (hits.map fun (r, s, i, _) => #[r, s, i]))]
  writeFields path (#[hdr.compress] ++ hits.map (·.2.2.2))

/-- The rows of the layout grouped by stated module, in the order of first appearance. -/
def layoutSections (rows : Array OSRExport.Discovery.Row) :
    Array (Name × Array OSRExport.Discovery.Row) := Id.run do
  let mut order : Array Name := #[]
  let mut groups : Std.HashMap Name (Array OSRExport.Discovery.Row) := {}
  for r in rows do
    unless groups.contains r.statedModule do order := order.push r.statedModule
    groups := groups.insert r.statedModule ((groups.getD r.statedModule #[]).push r)
  return order.map fun m => (m, groups.getD m #[])

/-- `data/not-migrated.tsv`: the rules with no statement (legacy id, reason).  `#` lines are
comments and the first other line is the header. -/
def readNotMigrated (path : System.FilePath) : IO (List (String × String)) := do
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter fun (l : String) =>
    !l.isEmpty && !l.startsWith "#"
  lines.drop 1 |>.mapM fun l => match l.splitOn "\t" with
    | [id, why] => pure (id, why)
    | _ => throw <| IO.userError s!"{path}: expected two columns: {l}"

/-- The Integration set and the fractional-power records, discovered from the layout and audited
section by section, with the cache if `req?` is given (see above). -/
unsafe def exportIntegration (outDir : String) (build : BuildInfo) (req? : Option CacheRequest) :
    MetaM (Nat × Nat) := do
  let cs := { integrationSet with notMigrated := ← readNotMigrated "data/not-migrated.tsv" }
  let path := (← IO.getEnv "OSR_LAYOUT").getD "data/layout-v2.tsv"
  let notes ← IO.ofExcept <| (OSRExport.Discovery.parseNotes
    (← IO.FS.readFile "data/rule-notes.tsv")).mapError IO.userError
  let noInstance ← IO.ofExcept <| (OSRExport.Discovery.parseNoInstance
    (← IO.FS.readFile "data/no-instance.tsv")).mapError IO.userError
  let noCommonDomain ← IO.ofExcept <| (OSRExport.Discovery.parseNoInstance
    (← IO.FS.readFile "data/no-common-domain.tsv")).mapError IO.userError
  let rows ← IO.ofExcept <| (OSRExport.Discovery.attachNotes
    (← OSRExport.Discovery.readLayout path) notes).mapError IO.userError
  let secs := layoutSections (← IO.ofExcept <|
    ((OSRExport.Discovery.attachNoInstance rows noInstance).bind
      (OSRExport.Discovery.attachNoCommonDomain · noCommonDomain)).mapError IO.userError)
  -- The cheap checks, on every row (see above); they give the entries.
  let mut located : Array (Array Calculus.CEntry) := #[]
  for (_, rows) in secs do
    located := located.push (← rows.mapM fun r => return entryOf (← OSRExport.Discovery.locateRow r))
  let all := (located.toList.map (·.toList)).flatten
  let ids := all.map (·.rule.id)
  unless (ids.foldl (fun (s : Std.HashSet String) i => s.insert i) {}).size == ids.length do
    throwError "duplicate rule identifiers in the {cs.title} catalogue"
  let pbuild := { build with sourceDigest := digestPlaceholder build.sourceDigest }
  let mut stats : CacheStats := {}
  let mut frags : Array SecFrag := #[]
  let mut keys : Array String := #[]
  for (stated, rows) in secs do
    match req? with
    | some req =>
      let key ← sectionKey req stated rows
      let (f, s) ← cached req "sec" stated key stats SecFrag.ofFields SecFrag.toFields
        (computeSection pbuild rows)
      frags := frags.push f; keys := keys.push key; stats := s
    | none =>
      frags := frags.push (← computeSection pbuild rows); keys := keys.push ""
  if let some req := req? then pruneCache req "sec" (secs.map (·.1))
  -- Conformance cases: for each pair (rules of section `si`, seeds of section `ti`), the seeds
  -- some rule of `si` applies to.
  let names := secs.map (·.1.toString)
  let old ← match req? with
    | some req => PairCache.read (req.dir / "pairs")
    | none => pure {}
  let valid := (names.zip keys).map fun (n, k) => req?.isSome && old.keys.get? n == some k
  -- For each section of seeds, the case of each seed some rule applies to (the first section
  -- of rules with a matching rule wins).
  let mut matched : Array (Std.HashMap Nat String) := #[]
  let mut hits : Array (Nat × Nat × Nat × String) := #[]
  let mut pstats : CacheStats := {}
  for ht : ti in [0:located.size] do
    let seeds := sectionSeeds located[ti].toList
    let mut first : Std.HashMap Nat String := {}
    for hs : si in [0:located.size] do
      let rules := sectionRules located[si].toList
      if rules.isEmpty || seeds.isEmpty then continue
      let mut m := #[]
      if valid[si]! && valid[ti]! then
        pstats := { pstats with hits := pstats.hits + 1 }
        m := old.hits.getD (names[si]!, names[ti]!) #[]
      else
        pstats := { pstats with misses := pstats.misses + 1 }
        m ← computePairCases rules seeds
      hits := hits ++ m.map fun (i, t) => (si, ti, i, t)
      first := m.foldl (fun h (i, t) => if h.contains i then h else h.insert i t) first
    matched := matched.push first
  if let some req := req? then
    if pstats.misses > 0 || old.keys.size != secs.size then
      PairCache.write (req.dir / "pairs") (names.zip keys) hits
  let mut cases : Array String := #[]
  for phase in [0, 1] do
    for ht : ti in [0:located.size] do
      let n := located[ti].size
      for i in [phase * n:phase * n + n] do
        cases := cases.push ((matched[ti]!.get? i).getD frags[ti]!.int.cases[i]!)
  let allRules := (located.toList.map fun s => sectionRules s.toList).flatten
  for h : j in [0:intExtraSeeds.length] do
    let (name, t) := intExtraSeeds[j]
    let trail := if j + 1 == intExtraSeeds.length then Trail.closeEnd else .comma
    cases := cases.push (← liftRender (renderElement (calcCaseJson name t (Calculus.rewrite allRules t)) trail))
  -- Assemble the Integration files.
  let token (d : String) := s!"\"sha256:{d}\""
  let ints := frags.map (·.int)
  let lastIdx := ints.toList.zipIdx.reverse.find? (fun (f, _) => !f.rules.isEmpty) |>.map (·.2)
  let mut ruleTexts : Array String := #[]
  for h : k in [0:ints.size] do
    let f := ints[k]
    if lastIdx == some k then ruleTexts := ruleTexts ++ f.rules.pop.push f.lastRule
    else ruleTexts := ruleTexts ++ f.rules
  let syms ← withCurrHeartbeats <|
    symbolTable (all.map (·.rule)) (ints.toList.map (·.symbols)).flatten.eraseDups
  let docText ← spliceArray (calcDocJson cs build ids syms placeholderArray).pretty ruleTexts
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.osr.json")
    (replaceAll docText (token pbuild.sourceDigest) (token build.sourceDigest) ++ "\n")
  let c := ints.foldl (fun a f => addCounts a f.counts) #[]
  let withFindings := (all.filter (!·.findings.isEmpty)).length
  let nSeeds := 2 * all.length + intExtraSeeds.length
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.report.json")
    ((calcReportJson cs build all.length withFindings c nSeeds).pretty ++ "\n")
  let findings := (all.filter (!·.findings.isEmpty)).map calcFinding
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.report.md")
    (calcReportMd cs build all.length c (ints.toList.flatMap (·.rows.toList)) findings nSeeds)
  let casesText ← spliceArray (calcCasesJson cs build placeholderArray).pretty cases
  IO.FS.writeFile (outDir ++ s!"/conformance/{cs.name}.cases.json") (casesText ++ "\n")
  -- Assemble the fractional-power records.
  let fracs := frags.map (·.frac)
  let nf := fracs.foldl (· + ·.records.size) 0
  let lastF := fracs.toList.zipIdx.reverse.find? (fun (f, _) => !f.records.isEmpty) |>.map (·.2)
  let mut texts : Array String := #[]
  for h : k in [0:fracs.size] do
    let f := fracs[k]
    if lastF == some k then texts := texts ++ f.records.pop.push f.lastRecord
    else texts := texts ++ f.records
  let fc := fracs.foldl (fun a f => addCounts a f.counts) #[]
  let fdoc ← spliceArray (fractionalDocJson build nf fc placeholderArray).pretty texts
  IO.FS.writeFile (outDir ++ "/integration.fractional_powers.json")
    (replaceAll fdoc (token pbuild.sourceDigest) (token build.sourceDigest) ++ "\n")
  IO.FS.writeFile (outDir ++ "/integration.fractional_powers.report.md")
    (fractionalMd build nf fc (fracs.toList.flatMap (·.rows.toList)))
  if req?.isSome then
    logInfo m!"integration: {stats.hits} of {stats.hits + stats.misses} sections and {pstats.hits} of {pstats.hits + pstats.misses} section pairs from the cache"
  return (all.length, nf)

unsafe def runExport : MetaM Unit := do
  let some outDir ← IO.getEnv "OSR_OUT_DIR" | throwError "OSR_OUT_DIR is not set"
  let some digest ← IO.getEnv "OSR_SOURCE_DIGEST" | throwError "OSR_SOURCE_DIGEST is not set"
  let toolchain := (← IO.FS.readFile "lean-toolchain").replace "\n" ""
  let build : BuildInfo :=
    { leanToolchain := toolchain, mathlibRevision := ← mathlibRevision, sourceDigest := digest }
  auditRegistry
  auditSettledHeads
  IO.FS.createDirAll (outDir ++ "/conformance")
  let registry := Json.mkObj [
    ("osr_format", Json.str formatVersion),
    ("cdbase", Json.str OMSymbol.cdbase),
    ("symbols", Json.arr (Registry.entries.map symbolJson).toArray)]
  IO.FS.writeFile (outDir ++ "/registry.json") (registry.pretty ++ "\n")
  for rs in ruleSets do
    let n ← exportRuleSet outDir build rs
    logInfo m!"exported {n} {rs.name} rules to {outDir}"
  let n ← exportLogic outDir build
  logInfo m!"exported {n} logic rules to {outDir}"
  let n ← exportCalcSet outDir build calculusSet
  logInfo m!"exported {n} calculus rules to {outDir}"
  let req? ← match ← IO.getEnv "OSR_EXPORT_CACHE" with
    | none => pure none
    | some path =>
      let req ← CacheRequest.read path
      let env ← getEnv
      checkGraph env req
      let outside := (codeModules env cachedCode).toList.filter (!req.engine.contains ·)
      unless outside.isEmpty do
        throwError "incremental export: the cached code uses {outside}, outside the engine modules of scripts/export.py (ENGINE)"
      pure (some req)
  let (n, nf) ← exportIntegration outDir build req?
  logInfo m!"exported {n} integration rules and {nf} fractional-power records to {outDir}"

#eval runExport
