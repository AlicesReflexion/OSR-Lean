# Rubi rule list

`rubi-rules.tsv` lists every rule of Rubi, the rule-based integrator, as
converted by the Open Symbolic Rules project from a later maintenance
revision of Rubi's source: 8,268 rules. Some rules appear more than once, in
two sections or under two numbers, so they state 7,521 distinct rules.
Together with the release rule list below, it is the set of rules this
repository aims to state and prove, and the source of the "not started" rows
of [STATUS.md](../STATUS.md) and the status page.

Columns, tab-separated, one rule per line after the header:

| Column | Content |
|---|---|
| `section` | Rubi section path, e.g. `1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m` |
| `rule` | Rule number within the section: the number a `legacyId` uses |
| `rubi_version` | `4.16.1` for a rule of Rubi 4.16.1, whose number is its number there; `4.17.3.0` for a later rule, numbered by the conversion |
| `pattern` | The integrand pattern, `Int[F, x_symbol]` |
| `conditions` | The rule's conditions, as a list |
| `result` | The antiderivative, which may contain further `Int[…]` |

Terms are written in Mathematica-style FullForm over the conversion's
vocabulary (`Add`, `Multiply`, `Power`, `Log`, Rubi helpers such as `Subst`
and `Simp`). Pattern variables keep Rubi's suffixes: `a_` is a pattern
variable, `a.` an optional one with a default value.

Rubi 4.17.3.0 renumbered parts of chapters 1, 7, and 9, and the list keeps
the sections of both, so a few section numbers appear twice with different
titles. The status inventory places every rule at its section and number in
the release (below) where the release has it, so the status page and the
tracking issues show each rule once.

## Release rule list

`rubi-release-rules.tsv` has the same columns for the 7,375 rules of the
Rubi 4.17.3.0 release (source commit `f7fa0fd`), numbered as in the
release; 687 of them are not in `rubi-rules.tsv`. Some of them are stated in Lean as release entries (legacy ids
`rubi@f7fa0fd…:<section>.m:<n>`).

The status inventory treats two rules, in either list, as the same rule when
their pattern, conditions, and result are equal after normalizing the terms:
`Star` is read as `Multiply`, nested `Add` and `Multiply` are flattened and
their arguments sorted, the conditions are compared as a set, and pattern
variables are renamed in order of first appearance. Each distinct rule of
either list is one row of the status page, placed at its section and number
in the release where the release has it, else at its place in
`rubi-rules.tsv`; the row lists its other locators. A release entry in Lean
counts for its row like any other record.

## Tracking issues

`tracking-issues.json` maps each chapter number to its tracking issue. The
status inventory reads it to link each chapter and section of the status page
to its issue.

## Provenance

Rubi (<https://github.com/RuleBasedIntegration/Rubi>) is MIT-licensed; its
license is in [LICENSE-rubi](LICENSE-rubi). The conversions are the `rules/`
and `editions/rubi-4.17.3.0/rules/` directories of OpenSymbolicRules
Integration at commit `cdbe5b7`, MIT-licensed; their license is in
[LICENSE-rubi-conversion](LICENSE-rubi-conversion). Both files were written
from them by `scripts/vendor_rubi_rules.py`; `rule` is the conversion's rule
id within the section. Do not edit them by hand;
regenerate them with that script.
