# Rubi rule list

`rubi-rules.tsv` lists every rule of Rubi, the rule-based integrator, as
converted by the Open Symbolic Rules project: 8,268 converted rules with
7,839 distinct section and rule-number pairs (a few Rubi rules convert into
more than one rule). It is the list of rules this repository aims to state
and prove, and the source of the "not started" rows of
[STATUS.md](../STATUS.md) and the status page.

Columns, tab-separated, one rule per line after the header:

| Column | Content |
|---|---|
| `section` | Rubi section path, e.g. `1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m` |
| `rule` | Rule number within the section (Rubi's `#n`) |
| `rubi_version` | Rubi release the rule was converted from (`4.16.1` or `4.17.3.0`) |
| `pattern` | The integrand pattern, `Int[F, x_symbol]` |
| `conditions` | The rule's conditions, as a list |
| `result` | The antiderivative, which may contain further `Int[…]` |

Terms are written in Mathematica-style FullForm over the conversion's
vocabulary (`Add`, `Multiply`, `Power`, `Log`, Rubi helpers such as `Subst`
and `Simp`). Pattern variables keep Rubi's suffixes: `a_` is a pattern
variable, `a.` an optional one with a default value.

Rubi 4.17.3.0 renumbered parts of chapters 1, 7, and 9. The list keeps the
sections of both releases, so a few section numbers appear twice with
different titles.

## Release rule list

`rubi-release-rules.tsv` has the same columns for the 7,375 rules of the
pinned Rubi 4.17.3.0 release (source commit `f7fa0fd`), the "later Rubi
maintenance release" of the status page. Some of them are stated in Lean as
release entries (legacy ids `rubi@f7fa0fd…:<section>.m:<n>`). The status
inventory compares each such entry with the rules of the same section in
`rubi-rules.tsv`, after normalizing the terms: `Star` is read as `Multiply`,
nested `Add` and `Multiply` are flattened and their arguments sorted, the
conditions are compared as a set, and pattern variables are renamed in order
of first appearance. An entry equal to a rule in all three of pattern,
conditions, and result is merged into that rule's row; any other entry keeps
its own row.

## Provenance

Rubi (<https://github.com/RuleBasedIntegration/Rubi>) is MIT-licensed; its
license is in [LICENSE-rubi](LICENSE-rubi). The conversions are the `rules/`
and `editions/rubi-4.17.3.0/rules/` directories of OpenSymbolicRules
Integration at commit `cdbe5b7`, MIT-licensed; their license is in
[LICENSE-rubi-conversion](LICENSE-rubi-conversion). Both files were written
from them by `scripts/vendor_rubi_rules.py`. Do not edit them by hand;
regenerate them with that script.
