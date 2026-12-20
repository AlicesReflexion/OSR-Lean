module

public import OSR.Integration
public import OSR.FractionalPower.Catalog

@[expose] public section

/-!
# Checks of a records module

`scripts/aggregate.py` writes one test module per module of `OSR/Records/`
(`OSRTest/Generated/Records/<Name>.lean`) that applies these checks to its lists, so a new
records module compiles only its own tests.  They are the per-entry checks that
`OSRTest/Integration` makes of `OSR.Integration.catalog` and `OSRTest/FractionalPower` of
`OSR.FractionalPower.catalog`.  Checks across records modules (identifiers unique in the whole
catalogue, each record naming a v1 rule) are made by the exporter, which reads the generated
catalogues `OSR.Catalogue.integration` and `OSR.Catalogue.fractional`.
-/

namespace OSRTest.RecordChecks

open OSR OSR.Calculus

/-! ## v1 entries (`integrationEntries`) -/

/-- Every variable in a residual integrand or substitution argument is supplied by the input
pattern.  An independence declaration supplies no value. -/
def boundVariables (es : List CEntry) : Bool :=
  es.all fun e =>
    let bound := e.rule.x :: e.rule.body.varList
    (e.rule.integrals ++ e.rule.substs).all fun (_, term) =>
      term.varList.all (bound.contains ·)

/-- Every rule is well formed (rules with residual integrals or substitutions: `recOk`). -/
def wellFormed (es : List CEntry) : Bool :=
  es.all fun e =>
    if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk
    else e.rule.wellFormed

/-- Residual integrals are well formed. -/
def recursiveIntegralsOk (es : List CEntry) : Bool :=
  es.all (·.rule.recOk)

/-- Every rule has an antiderivative shape. -/
def antiderivativeShape (es : List CEntry) : Bool :=
  es.all fun e => e.rule.shape == .antideriv ||
    e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst

/-- Conditions do not mention the bound variable. -/
def conditionsOk (es : List CEntry) : Bool :=
  es.all (·.rule.conditionsOk)

/-- Every entry has a legacy identifier, and none is listed as not migrated. -/
def legacyIdsMigrated (es : List CEntry) : Bool :=
  es.all fun e =>
    match e.rule.legacyId with
    | none => false
    | some id => Integration.notMigrated.all fun entry => entry.1 != id

/-- No finding claims that the registry lacks an interpretation the registry has. -/
def findingsAgreeWithRegistry (es : List CEntry) : Bool :=
  es.all fun e => [Domain.real, Domain.complex].all fun d =>
    OSR.Registry.mappingAssurance e.rule.symbols d == .unsupported ||
      !(e.findings.any (·.startsWith "complex: unsupported.")) || d == .real

/-- Identifiers are unique in the list and not used by `OSR.Integration.catalog`. -/
def idsNew (es : List CEntry) : Bool :=
  let ids := es.map (·.rule.id)
  ids.eraseDups.length == ids.length &&
    Integration.catalog.all fun e => !ids.contains e.rule.id

/-- The theorems an entry names. -/
def integrationTheorems (es : List CEntry) : List Lean.Name :=
  es.flatMap fun e => (e.proofs ++ e.counterexamples).map (·.2)

/-! ## Records of `fractional_powers/1` (`fractionalRecords`) -/

/-- A record lists each domain at most once. -/
def domainsDistinct (rs : List FractionalPower.Entry) : Bool :=
  rs.all (·.domainsDistinct)

/-- Rules are unique in the list and have no record in `OSR.FractionalPower.catalog`. -/
def fractionalIdsNew (rs : List FractionalPower.Entry) : Bool :=
  let ids := rs.map (·.rule.id)
  ids.eraseDups.length == ids.length &&
    FractionalPower.catalog.all fun e => !ids.contains e.rule.id

/-- The theorems a record names. -/
def fractionalTheorems (rs : List FractionalPower.Entry) : List Lean.Name :=
  rs.flatMap fun e => (e.proofs ++ e.counterexamples).map (·.2)

end OSRTest.RecordChecks
