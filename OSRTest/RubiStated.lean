module

public import OSR

meta import OSR

@[expose] public section

/-!
# Tests of the mechanically stated RUBI rules (`OSR.Rubi.Stated`)
-/

namespace OSRTest.RubiStated

open OSR OSR.Calculus

-- Counts written by scripts/state_rubi_rules.py for the export it read.
#guard Rubi.Stated.entries.length == 2655
#guard Rubi.Stated.unsupported.length == 3132
#guard Rubi.Stated.statedLegacyIds == Rubi.Stated.entries.filterMap (·.rule.legacyId)

-- Every stated rule says how it was stated.
#guard Rubi.Stated.entries.all fun e =>
  e.findings.any (·.startsWith "stated: transcribed mechanically")

-- Ids and legacy ids are unique, and no stated rule is also unsupported or
-- listed as not migrated.
#guard (Rubi.Stated.entries.map (·.rule.id)).eraseDups.length == Rubi.Stated.entries.length
#guard Rubi.Stated.statedLegacyIds.eraseDups.length == Rubi.Stated.statedLegacyIds.length
#guard Rubi.Stated.unsupported.all fun (l, why) =>
  !Rubi.Stated.statedLegacyIds.contains l && why.startsWith "unsupported"
#guard Integration.notMigrated.all fun (l, _) => !Rubi.Stated.statedLegacyIds.contains l
#guard Rubi.Stated.entries.all fun e =>
  (Integration.catalog.filter (·.rule.id == e.rule.id)).length == 1

end OSRTest.RubiStated
