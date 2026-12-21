# Many contributors at once: units, claims, and work lists

This page is for maintainers. It explains how OSR-Lean lets many people
prove rules at the same time without editing the same files, and which tools
keep that true. Contributors need only [CONTRIBUTING.md](../CONTRIBUTING.md).

## The guarantee

**Two pull requests from different contributors never edit the same
existing file.** Three parts of core v2's layout make this hold:

1. **One home per rule.** Each rule's proofs live in exactly one proofs
   module, `OSR/Rubi/C<chapter>/S<section>/Proofs<k>.lean`, which holds up
   to 25 consecutive rules of one section. `data/layout-v2.tsv`, written by
   the rule generator, maps every rule to its home and the theorem names
   that count as its proofs.
2. **Discovery by name.** The exporter finds a rule's proofs by those names
   and checks three things: each theorem's type is exactly the rule's
   statement, its axioms are only the standard ones, and it is declared in
   the rule's home module. A proof needs no catalogue entry. A
   counterexample's finding is its docstring. A new variant is listed in its
   unit's own `variants`. Proving a rule therefore never touches
   `Stated.lean` or any shared list.
3. **One holder per unit.** A unit is one proofs module, and only the
   contributor who claimed it edits it. Shared helpers go in **new** files,
   `S<section>/Lemmas/<Name>.lean` or `OSR/Toolkit/<Name>.lean`, and adding a
   file never conflicts.

`scripts/work/claims.py scope` (`just scope HANDLE`) checks a change against
the claims: it may edit or add only the proofs modules its author holds,
and otherwise only add new lemma or toolkit modules. A change that passes
cannot conflict with another change that passes for a different holder.
Edits to `Lemmas.lean`, `Stated.lean`, existing toolkits, heads, the core,
scripts, or build files are maintainers' work. They are reviewed on their
own, outside the claim flow.

## Units and claims

A unit is named by its module without the `OSR.Rubi.` prefix, for example
`C1.S1_1_1_2.Proofs2`. A section with 25 rules or fewer is a single unit,
`Proofs`. At the current statuses there are about 410 units with open rules,
with a median of about 13 open rules each.

Contributors claim a unit with the "Claim a unit" issue form. The issue
title names the unit, and the issue gets the `claim` label.
`data/claims.tsv` records the claims:

```
unit	handle	claimed	issue
C1.S1_1_1_2.Proofs2	someone	2027-01-04	123
```

`scripts/work/claims.py sync ISSUES.json PRS.json` computes the next claims
file from the open claim issues and pull requests (the JSON that
`gh issue list` and `gh pr list` print). It also prints the actions for a
maintainer to take. It never posts anything. The rules are:

- The earliest open claim for a unit wins, and later claims are refused
  with a pointer to other units.
- A contributor holds 1 unit until their first merged pull request, and up
  to 3 after that.
- A claim lapses if no pull request names its unit within 3 days, or if its
  pull request has no activity for 14 days.
- When a claim lapses or is released, its issue is closed and is never
  accepted again.

`claims.py check` validates the file against the layout.

## Work lists

`just work` (`scripts/work/work_lists.py`) writes `generated/work/` from
generated data only: the status inventory (`site/data.json`), the rule
lists in `data/`, the layout, and the claims. It writes:

- `index.md`: the work board, one row per unit, with its open rules, their
  difficulty, and its holder;
- `units/<unit>.md`: each open rule's statement (pattern, conditions, and
  result), its open domains, the task, its exponent signal, its residual
  integrals and special functions, its first finding, the most similar
  proved rule in the chapter with that rule's theorem and module, and an
  estimate of easy, medium, or hard;
- `good-first-proofs.md`: easy rules over ℝ in unclaimed units, each with a
  similar proved rule (similarity at least 0.6), no `heuristic:` finding, no
  special function, and at most one residual integral; at most two per unit;
- `work.json`: the same data, for agents and the site.

The exponent signal reads the pattern's exponents and the conditions that
force integers (`IntegerQ`, `IGtQ`, …). It says whether a v1 proof is
complete, or whether only a `fractional_powers/1` proof counts as full.
Similarity is the overlap of the heads that the two rules' patterns,
conditions, and results use. It is a hint for where to copy from, not a
judgment on the rule.

Publish `generated/work/` next to the status page after each `just status`,
at `/work/`.

`just scratch RULE` (`scripts/work/scratch.py`) writes a one-theorem file
under `.scratch/`. It has the unit's imports, the rule's statement, and the
theorem name, so contributors iterate at the cost of one proof (see
[AGENTS.md](../AGENTS.md)).

## Until core v2 lands

`scripts/work/layout.py` reads `data/layout-v2.tsv` when it exists.
Otherwise it derives the same placement from the status data with the
agreed conventions: 25 rules per module, release-numbered rules first, then
list-only rules. It marks every row it derives as provisional. The tests
(`python3 scripts/work/test_work.py`) use the fixture
`scripts/work/fixtures/layout-v2.tsv`.
