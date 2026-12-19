# Changes in this fork

This page lists the fork's changes to the OSR rules, their semantics and their
exports.  None of them changes the meaning or the status of an existing v1
record.

## Extension `fractional_powers/1`: non-integer exponents

OSR v1 reads `arith1#power(u, p)` only where `p` is an integer.  Most RUBI
rules for algebraic integrands carry symbolic exponents (`(a + b x)^m`,
`(a + b x^n)^p`) whose instances are fractional, so their v1 records say
nothing about those instances.  The extension gives the same rule data a second
reading in which such powers have a value
([`OSR/FractionalPower/Semantics.lean`](../OSR/FractionalPower/Semantics.lean)):

| Domain | Value of `u ^ p` | Defined where |
|---|---|---|
| ℝ | `Real.rpow u p` | `0 < u`, or `u ≠ 0` and `p ∈ ℤ` |
| ℂ | principal `Complex.cpow u p` | `u ∈ Complex.slitPlane`, or `u ≠ 0` and `p ∈ ℤ` |

and in addition, as in v1, wherever the exponent is a closed expression (no
variables) whose value is an integer `k`, with `k ≥ 0` or `u ≠ 0`.  So `a^2` and
`(b c)^(-1)` keep their v1 meaning, including `0^2 = 0`; a power with a
symbolic exponent needs a positive real base, a complex base off the cut, or a
nonzero base with an integer exponent value.  Every other symbol keeps its v1
meaning.

Where v1 defines an expression, the extension gives it the same value
(`evalF_eq_eval`).  At a positive real base, and at a complex base off the cut,
the extension's power is `exp(p ln u)`, CMP 1 of `arith1#power`
(`real_pow_cmp1`, `complex_pow_cmp1`).

The statement of a rule under the extension, `CRule.HoldsF r d`, is the v1
statement `CRule.Holds r d` with `evalF` and `DefinedF` in place of `eval` and
`Defined`.  Proofs are written once over any field with a `PowerCalc`
structure (the derivative of `u ↦ u^p` where it is defined, shifts of the
exponent by integers, openness of definedness) and instantiated over ℝ and ℂ.

The boundaries are tested in
[`OSRTest/FractionalPower.lean`](../OSRTest/FractionalPower.lean): a negative real
base and a complex base on the cut have no non-integer power; zero has no power
with a symbolic exponent, and `0^(-1)` is undefined while `0^2` is defined.
Each exclusion is necessary: the real `(-1)^(1/2)` of Mathlib is not a square
root of `-1`, the power primitive of exponent `-1/2` has no derivative at zero,
and the principal square root has no complex derivative on the cut.

### Records and export

[`OSR/FractionalPower/Catalog.lean`](../OSR/FractionalPower/Catalog.lean) lists
the extension's records: a rule of the v1 Integration catalogue and the
theorems that prove it under the extension.  `just export` audits every record
(the rule equals the v1 catalogue entry; each theorem has type exactly
`OSR.Calculus.CRule.HoldsF <rule> <domain>` and uses only the standard axioms)
and writes `integration.fractional_powers.json` and its report beside the v1
files.  Each verification carries `"extension": "fractional_powers/1"`, and
the file's `extension` object states the semantics above.  A record is
certified when it is proved and the mapping of every symbol of the rule other
than `arith1#power` is certifiable in that domain, exactly as in v1.

The theorems of a record may live in any module: the export records each
theorem's own module.  New proofs under the extension go in the module of the
rule's Rubi section (`OSR/Rubi/Section<…>.lean`), named
`<declaration>_holdsF_real` and `<declaration>_holdsF_complex` so they do not
clash with the v1 theorems; the section module imports
`OSR.FractionalPower.Toolkit`, and the catalogue imports the section module
and gains one `Entry`.  The rules above predate the section modules and keep
their names in `OSR.FractionalPower`.

A rule whose conditions no integer exponent meets (for example `0 < p < 1`)
gets no v1 proof: its integrand is never defined under v1, so a v1 proof would
be vacuous.  Its v1 records stay unproved, and it is proved under the
extension only.

### Rules proved under the extension

38 rules, each over ℝ and all but two over ℂ (theorem names in
`OSR.FractionalPower`, `<name>_real` and `<name>_complex`):

| Rule (`integration.` omitted) | Theorem stem |
|---|---|
| `power` | `power` |
| `linear_power_nondegenerate` | `linearPowerNondeg` |
| `linear_linear_power` | `linLinPow` |
| `rubi_1_1_3_2_r{3,6,83}_nondegenerate` | `rubi1132r3Nondeg`, `rubi1132r6Nondeg`, `rubi1132r83Nondeg` |
| `power_log_linear_nondegenerate` (ℝ only) | `powerLogLinearNondeg` |
| `power_log_binomial_nondegenerate` (ℝ only) | `logBinWeightedNondeg` |
| `rubi_1_1_1_3_r{19,24,25,26,27,28,30}_nondegenerate` | `rubi1113r19Nondeg`, `rubi1113r24Nondeg`, …, `rubi1113r30Nondeg` |
| `linear_times_two_powers_nondegenerate` | `linTwoPowNondeg` |
| `power_binomial_times_linear_nondegenerate` | `binomPowLinNondeg` |
| `split_linear_factor_binomial` | `splitBinomial` |
| `rubi_1_1_3_3_r15_nondegenerate` | `rubi1133r15Nondeg` |
| `rubi_1_1_3_4_r{27,28,29}_nondegenerate` | `rubi1134r27Nondeg`, `rubi1134r28Nondeg`, `rubi1134r29Nondeg` |
| `rubi_1_1_3_4_r{27,28,29}_integer_order_free` | `rubi1134r27IntOrderFree`, `rubi1134r28IntOrderFree`, `rubi1134r29IntOrderFree` |
| `rubi_1_1_3_5_r{7,8,30,31}_nondegenerate` | `rubi1135r7Nondeg`, `rubi1135r8Nondeg`, `rubi1135r30Nondeg`, `rubi1135r31Nondeg` |
| `linear_times_trinomial_power_nondegenerate` | `linTrinomPowNondeg` |
| `quadratic_power_reduction` | `quadPowReduce` |
| `rubi_1_2_1_2_r67_nondegenerate` | `rubi1212r67Nondeg` |
| `release4173_1_1_2_8_r{43,112}_nondegenerate` | `r1128c43Nondeg`, `r1128c112Nondeg` |
| `release4173_1_1_1_1_r4` | `r1111c4` |
| `release4173_1_1_2_2_r4`, `release4173_1_1_2_4_r20`, `release4173_1_2_2_2_r16` | `r1122c4`, `r1124c20`, `r1222c16` |

Over ℂ, the two power-logarithm rules are not proved: the principal
logarithm is not differentiable on its cut, where `ln` is still defined.

## Integer order-free variants of RUBI 1.1.3.4 #27, #28 and #29

The order-free generalizations `integration.rubi_1_1_3_4_r{27,28,29}_order_free`
drop RUBI's order conditions and are proved under v1, where every exponent is
an integer.  Under the extension they fail: their replacements contain `e^n`,
which has no real value for `e < 0` and a non-integer `n`, while the integrand
can be defined there.  The new rules
`integration.rubi_1_1_3_4_r{27,28,29}_integer_order_free`
([`OSR/Rubi/Section1_1_3_4.lean`](../OSR/Rubi/Section1_1_3_4.lean))
add back only `n ∈ ℤ`, which RUBI's `IGtQ[n, 0]` already implies.  The test
`r27_order_free_not_fractional` refutes the order-free #27 under the extension
over ℝ (at `e = -1`, `n = 1/2`, `m = 1`, near `x = 1`).  They are
derived rules of the v1 Integration catalogue, proved under v1 over ℝ and ℂ by
the order-free lemmas, and under the extension over ℝ and ℂ for arbitrary `m`
and `p`.  The order-free and strengthened rules stay as they are.
