# Worked example: section 7.1.1, (a+b arcsinh(c x))^n

Section 7.1.1 of Rubi has three rules, all stated in Lean. Over ℝ, one is
proved as transcribed, and two are refuted as transcribed and proved with a
strengthened condition. Over ℂ, all three are open. It shows every step a
section needs: the rule data, the Lean statement, a proof, a counterexample, a
strengthened variant, and the catalogue entries. Copy the pattern from here.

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

Each rule is a value of type `CRule` (`OSR/Calculus.lean`). Rule 1 is
`rubi711r1` in
[`OSR/IntegrationRec152.lean`](../OSR/IntegrationRec152.lean) (line 66):

```lean
/-- RUBI 7.1.1 #1 -/
def rubi711r1 : CRule where
  id := "integration.rubi_7_1_1_r1"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.1 (a+b arcsinh(c x))^n:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow …)) (.app2 .mul (… (.var "n")) (.var "I1")))
  integrals := [("I1", …)]
  independent := ["a", "b", "c", "n"]
  conditions := [.gt (.var "n") (.int 0)]
  priority := 11843
  description := "RUBI 7.1.1 #1"
  provenance := migrated "rubi:7 …/7.1.1 (a+b arcsinh(c x))^n:1" "7 …/7.1.1 (a+b arcsinh(c x))^n.m#1"
```

What to notice:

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

`rubi711r1.Holds .real` unfolds to `AntiderivRecHolds`: wherever the
integrand is defined near `t` and the conditions hold, the residual
integrands are defined near `t`, and for every choice of antiderivatives
for them, the result is defined near `t` and has derivative equal to the
integrand at `t` (see [Residual integrals](integration.md#residual-integrals)).

## 3. A proof: rule 1 over ℝ

`rubi711r1_real` in `OSR/IntegrationRec152.lean` (line 279) has the
standard shape of a by-parts proof:

```lean
theorem rubi711r1_real : rubi711r1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rubi711r1.conditions rubi711r1.body rubi711r1.result rubi711r1.integrals
  intro env hc t hF
  -- n is an integer kn (powers are interpreted for integer exponents only)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi711r1, Defined, eval, Interp.real, hk_n] at h
  -- the condition n > 0
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi711r1])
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

## 4. A counterexample: rule 2 over ℝ

Rule 2 divides by `b c (n + 1)`, and its conditions allow `b = 0`. In Rubi
that case never reaches this rule, because Mathematica simplifies
`a + 0 arcsinh(c x)` first; an OSR rule is stated on its own. The rule is
kept as transcribed and refuted. `rubi711r2_counterexample_real` in
[`OSR/IntegrationRec124.lean`](../OSR/IntegrationRec124.lean) (line 969)
gives the witness `a = 1`, `n = -3`, the other metavariables `0`, at
`x = 1`:

```lean
theorem rubi711r2_counterexample_real : ¬ rubi711r2.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi711r2.conditions rubi711r2.body rubi711r2.result rubi711r2.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" then -3 else if s = "a" then 1 else 0) (1 : ℝ) …
```

`not_antiderivRecHolds_result` (in `OSR/Calculus.lean`) needs the conditions to
hold at the witness, the integrand to be defined near the point, and the
result to be undefined there. The other lemmas of this family, in the same
file, are `not_antiderivHoldsUnder` (no residual integrals),
`not_antiderivRecHolds_integrand` (a residual integrand is undefined), and
`not_antiderivSubstHolds_result` and `not_antiderivSubstHolds_integrand`
(substitution rules).

The same witness read over ℂ refutes the rule there too:
`OSR.Lp66Cx6.rubi711r2_counterexample_complex` in
[`OSR/Handoff/Lp66Cx6.lean`](../OSR/Handoff/Lp66Cx6.lean) (line 80). Rule 3 is
refuted with every metavariable `0`, where its residual integrand
`x^n cosh(−a/b + x/b)` divides by `b` (`rubi711r3_counterexample_real` in
`OSR/IntegrationRec196.lean`, line 2527, and
`OSR/Handoff/Lp66Cx14.lean`, line 220, over ℂ).

## 5. A strengthened variant: rule 2 with b c (n + 1) ≠ 0

The refuted rule stays in the catalogue. Beside it, a strengthened variant
adds the missing condition under its own id, with `_nondegenerate`
appended. `rubi711r2Nondeg` in
[`OSR/IntegrationNum1/InverseHyperbolic.lean`](../OSR/IntegrationNum1/InverseHyperbolic.lean)
(line 15) copies `rubi711r2` and appends one condition:

```lean
def rubi711r2Nondeg : CRule where
  id := "integration.rubi_7_1_1_r2_nondegenerate"; legacyId := some "rubi:…/7.1.1 (a+b arcsinh(c x))^n:2"
  …
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
```

Its `legacyId` is the parent's, so the inventory counts rule 7.1.1 #2 as
proved once the variant is. The proof, `rubi711r2Nondeg_real` in
[`OSR/IntegrationRec239.lean`](../OSR/IntegrationRec239.lean) (line 109), reads
both conditions with `hc`, splits `b c (n + 1) ≠ 0` into `b ≠ 0`, `c ≠ 0`, and
`n + 1 ≠ 0`, and differentiates `sqrt(1 + c² x²) (a + b arsinh(c x))^(n+1)`.
`rubi711r3Nondeg_real` (line 198) proves rule 3 with `b c ≠ 0` by substitution.

A *corrected* variant (`_corrected`) is used instead when the condition is not
enough and the result itself must change; see
[`OSR/IntegrationCorrected.lean`](../OSR/IntegrationCorrected.lean).

## 6. The catalogue entries

Nothing is exported unless it is in `OSR.Integration.catalog`. Each rule gets
one `CEntry` (`OSR/Calculus.lean`, line 1062) that names its declaration, its
proofs and counterexamples per domain, and its findings. The entry for rule 2
in [`OSR/Integration.lean`](../OSR/Integration.lean) (line 8445):

```lean
{ rule := rubi711r2, ruleDecl := ``rubi711r2, proofs := [], unproved := [.complex],
  counterexamples := [(.real, ``rubi711r2_counterexample_real)],
  findings := [
    "counterexample: at a = 1, n = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi711r2_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add.",
    …,
    recFinding,
    condFinding "LtQ[n, -1]",
    optionalFinding "a., b. and c."] },
```

and for its variant (line 20568):

```lean
{ rule := rubi711r2Nondeg, ruleDecl := ``rubi711r2Nondeg,
  proofs := [(.real, ``rubi711r2Nondeg_real)],
  unproved := [.complex],
  findings := [
    "strengthened: the condition b*c*(n + 1) ≠ 0 (relation1#neq) is appended to the converted v0.1 conditions. This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of the counterexample to integration.rubi_7_1_1_r2, which stays refuted.",
    "domain: proved over ℝ only; the complex domain is unproved.",
    …] },
```

The helpers `recFinding`, `condFinding`, and `optionalFinding` in
[`OSR/IntegrationFindings.lean`](../OSR/IntegrationFindings.lean) write the
standard findings. The exporter (`scripts/Export.lean`) checks that every
theorem named in an entry has exactly the type `rule.Holds d` or
`¬ rule.Holds d`, and audits its axioms.

## 7. What is still open here

All three rules are open over ℂ. `transc1#arcsinh` is interpreted over ℂ as the
principal value `log (z + sqrt (z² + 1))` off its branch cuts, with a
provisional mapping, so a complex proof of rule 1 or of a variant would be
counted as "proved, mapping provisional". Proving `rubi711r1` over ℂ, or
refuting it at a point on a branch cut, is a good first complex task.
