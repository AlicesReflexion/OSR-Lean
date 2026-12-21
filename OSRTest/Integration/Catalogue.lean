module

public import OSR.Integration
public import OSR.Calculus.Catalog

meta import OSR.Integration
meta import OSR.Calculus.Catalog

@[expose] public section

/-!
# Integration tests: catalogue-wide properties of `OSR.Integration.catalog`

These tests check the entries listed in `OSR/Integration.lean` (`OSR.Integration.catalog`);
the entries of the modules of `OSR/Records/` are checked by their own generated tests
(`OSRTest/RecordChecks.lean`) and by the exporter.
-/

namespace OSRTest.Integration.Catalogue

open OSR OSR.Calculus OSR.Integration

-- Every variable in a residual integrand or substitution argument must be
-- supplied by the input pattern. An independence declaration supplies no value.
#guard Integration.catalog.all fun e =>
  let bound := e.rule.x :: e.rule.body.varList
  (e.rule.integrals ++ e.rule.substs).all fun (_, term) =>
    term.varList.all (bound.contains ·)

-- The twenty rules of the syntactic inventory (FreeQ or NeQ conditions,
-- registered heads, no Int in the result) are migrated or reported, plus
-- 110 rules with residual integrals and seven unmigrated ones.
#guard Integration.catalogVerified.length + Integration.notMigratedListed.length == 3380
#guard Integration.notMigratedListed.length == 529
-- No finding claims that the registry lacks an interpretation the registry has.
#guard Integration.catalog.all fun e => [Domain.real, Domain.complex].all fun d =>
  OSR.Registry.mappingAssurance e.rule.symbols d == .unsupported ||
    !(e.findings.any (·.startsWith "complex: unsupported.")) || d == .real
-- A RUBI rule is catalogued once; independently identified strengthened and
-- generalized variants may share the source rule's legacy id.
#guard
  let ls := (Integration.catalogVerified.filter fun e =>
      !e.findings.any (·.startsWith "strengthened:") &&
      !e.findings.any (·.startsWith "generalized:")).filterMap (·.rule.legacyId)
  ls.eraseDups.length == ls.length
#guard (Integration.catalogVerified.filter (·.rule.shape == .antiderivRec)).length == 2208
#guard (Integration.catalogVerified.filter (!·.rule.conditions.isEmpty)).length == 2682
-- RUBI rules with EqQ conditions are stated with relation1#eq (Cond.eq).
#guard (Integration.catalogVerified.filter fun e =>
    e.rule.conditions.any fun | .eq _ _ => true | _ => false).length == 1341

-- Identifiers are unique, every rule is well formed and has the antiderivative shape.
#guard (Integration.catalog.map (·.rule.id)).eraseDups.length == Integration.catalog.length
#guard Integration.catalog.all fun e =>
  match e.rule.legacyId with
  | none => false
  | some id => Integration.notMigrated.all fun entry => entry.1 != id
#guard Integration.catalog.all fun e =>
  if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk
  else e.rule.wellFormed
#guard Integration.catalog.all (·.rule.recOk)
#guard Integration.catalog.all fun e => e.rule.shape == .antideriv ||
  e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst
#guard Integration.catalog.all (·.rule.conditionsOk)
#guard Calculus.catalog.all (·.rule.conditionsOk)

-- Every migrated rule is proved or refuted in at least one domain (a few
-- numerically found counterexamples are established over ℂ only).
#guard Integration.catalogVerified.all fun e =>
  [Domain.real, Domain.complex].any fun d =>
    (e.proofs.lookup d).isSome || (e.counterexamples.lookup d).isSome

-- No Calculus rule has the antiderivative shape: the Calculus set is unchanged.
#guard Calculus.catalog.all (·.rule.shape != .antideriv)
end OSRTest.Integration.Catalogue
