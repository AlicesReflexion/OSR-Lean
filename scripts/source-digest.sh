#!/usr/bin/env bash
# Deterministic digest of every input that determines the exported rules:
# Lean sources, the exporter, the rule layout and its notes, the not-migrated list, Lake configuration, the dependency manifest and the toolchain.
# Prints a lowercase hex SHA-256.
set -euo pipefail
cd "$(dirname "$0")/.."
{
  find OSR -name '*.lean' -print
  printf '%s\n' OSR.lean lakefile.toml lake-manifest.json lean-toolchain scripts/Export.lean \
    OSRExport/Discovery.lean OSRExport/RuleIndex.lean OSRExport/SettledHeads.lean OSRExport/StandardForm.lean OSRText/Json.lean OSRText/StandardForm.lean OSRText/Table.lean data/layout-v2.tsv data/no-instance.tsv data/no-common-domain.tsv data/not-migrated.tsv data/rule-notes.tsv
} | LC_ALL=C sort | tr '\n' '\0' | xargs -0 sha256sum | sha256sum | cut -d' ' -f1
