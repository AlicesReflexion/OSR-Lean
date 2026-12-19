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

## Provenance

Rubi (<https://github.com/RuleBasedIntegration/Rubi>) is MIT-licensed. The
conversion is the `rules/` directory of OpenSymbolicRules Integration at
commit `cdbe5b7`, MIT-licensed; its license is in
[LICENSE-rubi-conversion](LICENSE-rubi-conversion). The file was written
from it by `scripts/vendor_rubi_rules.py`. Do not edit it by hand; regenerate
it with that script.
