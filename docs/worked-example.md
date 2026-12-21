# Worked example: section 7.1.1, (a+b arcsinh(c x))^n

Section 7.1.1 of Rubi has three rules. Rule 1 is proved as transcribed, over ℝ
and over ℂ, for every exponent. Rules 2 and 3 are refuted as transcribed and
proved with a strengthened condition. It shows every step a section needs: the
rule data, the Lean statement, proofs, a counterexample, and a strengthened
variant. Copy the pattern from here.

Everything is in one directory, [`OSR/Rubi/C7/S7_1_1/`](../OSR/Rubi/C7/S7_1_1/),
in the namespace `OSR.Rubi.S7_1_1`: the rules in `Stated.lean`, and their proofs
and variants in `Proofs.lean`.

## 1. The rule data

Every Rubi rule is a line of the Rubi 4.17.3.0 release list
[`data/rubi-release-rules.tsv`](../data/rubi-release-rules.tsv), of the
later rule list [`data/rubi-rules.tsv`](../data/rubi-rules.tsv), or of both
(columns in [`data/README.md`](../data/README.md)). Section 7.1.1 is the same
three lines in each; its section path is
`7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.1 (a+b arcsinh(c x))^n`.

| # | Pattern | Conditions | Result |
|---|---|---|---|
| 1 | `Int[(a. + b. Asinh[c. x_])^n., x_]` | `FreeQ[{a, b, c}, x]`, `GtQ[n, 0]` | `x (a + b Asinh[c x])^n − b c n Int[x (a + b Asinh[c x])^(n−1) / Sqrt[1 + c² x²], x]` |
| 2 | `Int[(a. + b. Asinh[c. x_])^n_, x_]` | `FreeQ[{a, b, c}, x]`, `LtQ[n, -1]` | `Sqrt[1 + c² x²] (a + b Asinh[c x])^(n+1) / (b c (n+1)) − c/(b (n+1)) Int[x (a + b Asinh[c x])^(n+1) / Sqrt[1 + c² x²], x]` |
| 3 | `Int[(a. + b. Asinh[c. x_])^n_, x_]` | `FreeQ[{a, b, c, n}, x]` | `1/(b c) Subst[Int[x^n Cosh[−a/b + x/b], x], x, a + b Asinh[c x]]` |

(The table abbreviates the FullForm in the file.) Rules 1 and 2 integrate by
parts and leave a residual integral; rule 3 substitutes `u = a + b arcsinh(c x)`.

## 2. The statement

Each rule is a value of type `CRule` (`OSR/Calculus.lean`). Rule 1 in
[`Stated.lean`](../OSR/Rubi/C7/S7_1_1/Stated.lean):

```lean
/-- RUBI 7.1.1 #1 -/
def rule1 : CRule where
  id := "integration.rubi_7_1_1_r1"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.1 (a+b arcsinh(c x))^n:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow …)) (.app2 .mul (… (.var "n")) (.var "I1")))
  integrals := [("I1", …)]
  independent := ["a", "b", "c", "n"]
  conditions := [.gt (.var "n") (.int 0)]
  priority := 11843
  description := "RUBI 7.1.1 #1"
  provenance := …
```

What to notice:

- The declaration is `rule` + the rule's number in its section (`listRule` + the
  number for a rule only the later list has).
- `id` is `integration.rubi_` + the section number with `_` for `.` + `_r` + the
  rule number. `legacyId` is `rubi:` + the section path from the TSV + `:` +
  the rule number; the status inventory matches rules to the TSV by it.
- `shape` is `.antideriv` when the result has no `Int`, `.antiderivRec` when it
  has residual integrals (each becomes a hole `I1`, `I2`, … listed in
  `integrals`), and `.antiderivSubst` for `Subst[Int[…], x, g]` (rule 3, with
  `substs`).
- The transcription keeps Rubi's terms without simplification: `Multiply`
  and `Add` become left-nested binary `.mul` and `.add`, and `Sqrt[u]` is
  `.app2 .root u (.int 2)`. Optional wildcards (`a.`) become ordinary
  metavariables.
- `FreeQ` becomes `independent`; `GtQ[n, 0]` becomes `.gt (.var "n") (.int 0)`.
  [docs/integration.md](integration.md#encoding) lists the encoding of every
  condition.

The statement `rule1.Holds .real` unfolds to `AntiderivRecHolds`: wherever the
integrand is defined near `t` and the conditions hold, the residual
integrands are defined near `t`, and for every choice of antiderivatives
for them, the result is defined near `t` and has derivative equal to the
integrand at `t` (see [Residual integrals](integration.md#residual-integrals)).

The rule's row in [`data/layout-v2.tsv`](../data/layout-v2.tsv) names its
declaration, the module that states it, and the module its proofs must be in
(shown one column per line):

```text
id                integration.rubi_7_1_1_r1
section           7.1.1
stated_module     OSR.Rubi.C7.S7_1_1.Stated
proofs_module     OSR.Rubi.C7.S7_1_1.Proofs
rule_declaration  OSR.Rubi.S7_1_1.rule1
theorems          OSR.Rubi.S7_1_1.rule1_real OSR.Rubi.S7_1_1.rule1_complex …
```

## 3. A proof: rule 1 over ℝ

`rule1_real` in [`Proofs.lean`](../OSR/Rubi/C7/S7_1_1/Proofs.lean) has the
standard shape of a by-parts proof:

```lean
theorem rule1_real : rule1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1.conditions rule1.body rule1.result rule1.integrals
  intro env hc t hF
  -- n is an integer kn (powers are interpreted for integer exponents only)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule1, Defined, eval, Interp.real, hk_n] at h
  -- the condition n > 0
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule1])
    …
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · -- the residual integrand is defined near t
  · -- the result is defined near t
  · -- the derivative: product rule, chain rule through Real.arsinh, then field_simp; ring
```

The three goals after `refine` are the three parts of the statement:
definedness of each residual integrand near `t`, definedness of the result
near `t`, and the derivative at `t`. `Φ "I1"` stands for an arbitrary
antiderivative of the residual integrand, with derivative `hΦ`.

The name is all the wiring there is: the exporter looks for `rule1_real`,
`rule1_complex`, `rule1_fractional_real`, … in the row's proofs module.

## 4. Every exponent, over ℝ and over ℂ

`rule1_real` covers integer `n` only, because v1 interprets a power only at an
integer exponent. The same rule data under the extension `fractional_powers/1`
covers every exponent. One proof over any field serves both domains; its
hypotheses are the calculus of powers (`PowerCalc`), of the inverse functions
(`InvCalc`), and of the order (`OrdCalc`):

```lean
theorem rubi711r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  …

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi711r1_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi711r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex
```

With these the rule counts as fully proved in both domains.

## 5. A counterexample: rule 2 over ℝ

Rule 2 divides by `b c (n + 1)`, and its conditions allow `b = 0`. In Rubi
that case never reaches this rule, because Mathematica simplifies
`a + 0 arcsinh(c x)` first; an OSR rule is stated on its own. The rule is
kept as transcribed and refuted. The witness is `a = 1`, `n = -3`, the other
metavariables `0`, at `x = 1`:

```lean
/-- counterexample: at a = 1, n = -3 and the other metavariables 0 the conditions hold and the
integrand is defined everywhere, but the result is not defined at x = 1. … -/
theorem rule2_listRule2_counterexample_real : ¬ rule2_listRule2.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule2_listRule2.conditions …
  refine not_antiderivRecHolds_result (fun s => if s = "n" then -3 else if s = "a" then 1 else 0) (1 : ℝ) …
```

The docstring is the rule's finding in the export, so it must say what fails;
the export refuses a counterexample without one. (The section has two
records of rule 2, one transcribed from the release, `rule2`, and one from the
later list, `rule2_listRule2`; both are refuted.)

`not_antiderivRecHolds_result` (in `OSR/Calculus.lean`) needs the conditions to
hold at the witness, the integrand to be defined near the point, and the
result to be undefined there. The other lemmas of this family, in the same
file, are `not_antiderivHoldsUnder` (no residual integrals),
`not_antiderivRecHolds_integrand` (a residual integrand is undefined), and
`not_antiderivSubstHolds_result` and `not_antiderivSubstHolds_integrand`
(substitution rules).

Rule 3 is refuted with every metavariable `0`, where its residual integrand
`x^n cosh(−a/b + x/b)` divides by `b` (`rule3_counterexample_real`,
`rule3_counterexample_complex`).

## 6. A strengthened variant: rule 2 with b c (n + 1) ≠ 0

The refuted rule stays. Beside it, a strengthened variant adds the missing
condition under its own id, with `_nondegenerate` appended. It is declared in
`Proofs.lean`, copies the rule, and appends one condition:

```lean
def rule2_nondegenerate : CRule where
  id := "integration.rubi_7_1_1_r2_nondegenerate"; legacyId := some "rubi:…/7.1.1 (a+b arcsinh(c x))^n:2"
  …
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
```

Its `legacyId` is the parent's, so the inventory counts rule 7.1.1 #2 as
proved once the variant is. It has its own row in `data/layout-v2.tsv`, with the
declaration `OSR.Rubi.S7_1_1.rule2_nondegenerate`, and its own line in
[`data/rule-notes.tsv`](../data/rule-notes.tsv), which says what was added:

```text
integration.rubi_7_1_1_r2_nondegenerate	strengthened: the condition b*c*(n + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. …
```

The proof, `rule2_nondegenerate_real`, reads both conditions with `hc`, splits
`b c (n + 1) ≠ 0` into `b ≠ 0`, `c ≠ 0`, and `n + 1 ≠ 0`, and differentiates
`sqrt(1 + c² x²) (a + b arsinh(c x))^(n+1)`. `rule2_nondegenerate_fractional_real`
and `rule2_nondegenerate_fractional_complex` prove it for every exponent, and
`rule3_nondegenerate_real` proves rule 3 with `b c ≠ 0` by substitution.

A *corrected* variant (`_corrected`) is used instead when the condition is not
enough and the result itself must change; the ids in `data/layout-v2.tsv` that end in
`_corrected` are examples.

## 7. What the export checks

`just export` reads the layout and finds the theorems. For each it checks that
the theorem is in the row's proofs module, that its type is exactly the one its
name says (`rule1.Holds .real` for `rule1_real`), written with the rule's own
name, and that it uses only the axioms `propext`, `Classical.choice`, and
`Quot.sound`. `OSRTest/Discovery.lean` tests that it refuses each mistake.
