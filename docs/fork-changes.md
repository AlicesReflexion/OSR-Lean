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

A theorem `<rule>_fractional_real` or `<rule>_fractional_complex` in the rule's
proofs module is a record of the extension ([CONTRIBUTING.md](../CONTRIBUTING.md#theorems)).
`just export` audits every record (each theorem has type exactly
`OSR.Calculus.CRule.HoldsF <rule> <domain>` and uses only the standard axioms)
and writes `integration.fractional_powers.json` and its report beside the v1
files.  `just export` audits only the Rubi sections whose inputs changed since the last export and
takes the others from a cache keyed on the compiled modules each section
depends on; `just export
--full` audits everything, and `just determinism` requires both to write the
same bytes (see the section "Incremental export" of `scripts/Export.lean`).
Each verification carries `"extension": "fractional_powers/1"`, and the file's
`extension` object states the semantics above.  A record is certified when it
is proved and the mapping of every symbol of the rule other than
`arith1#power` is certifiable in that domain, exactly as in v1.

A record can also refute its rule in a domain, with a theorem
`<rule>_fractional_counterexample_<domain>` of type exactly
`¬ OSR.Calculus.CRule.HoldsF <rule> <domain>`
(see [Integration proofs](integration-proofs.md#counterexamples-under-fractional_powers1)).

A rule whose conditions no integer exponent meets (for example `0 < p < 1`)
gets no v1 proof: its integrand is never defined under v1, so a v1 proof would
be vacuous.  Its v1 records stay unproved, and it is proved under the
extension only.

### Rules proved under the extension

The first 38 rules, each over ℝ and all but two over ℂ (names from before the core v2 layout;
`data/rename-v2.tsv` has the new ones):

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
([`OSR/Rubi/C1/S1_1_3_4/`](../OSR/Rubi/C1/S1_1_3_4/))
add back only `n ∈ ℤ`, which RUBI's `IGtQ[n, 0]` already implies.  The test
`r27_order_free_not_fractional` refutes the order-free #27 under the extension
over ℝ (at `e = -1`, `n = 1/2`, `m = 1`, near `x = 1`).  They are
derived rules of the v1 Integration catalogue, proved under v1 over ℝ and ℂ by
the order-free lemmas, and under the extension over ℝ and ℂ for arbitrary `m`
and `p`.  The order-free and strengthened rules stay as they are.

## Mechanically stated rules

The Rubi rules that had no statement are stated by
[`scripts/state_rubi_rules.py`](../scripts/state_rubi_rules.py) from the
vendored rule lists (`data/rubi-rules.tsv`, `data/rubi-release-rules.tsv`).
It adds each rule to the `Stated.lean` of its section
(`OSR/Rubi/C<chapter>/S<section>/`), a row to `data/layout-v2.tsv`, and its
notes to `data/rule-notes.tsv`; a rule that cannot be stated is listed in
`data/not-migrated.tsv` with the reason.  Nothing already there changes.  Names,
ids, legacy ids, descriptions and provenance follow CONTRIBUTING.md; a rule of
the list numbered by the conversion (Rubi version 4.17.3.0 in
`data/rubi-rules.tsv`) has the provenance `migratedList`
(`OSR/Rubi/Stated/Common.lean`), with the OpenSymbolicRules Integration commit
the lists come from and Rubi revision 4.17.3.0.  A new rule is unproved in both
domains (ℂ is unsupported where the registry has no complex interpretation of a
symbol), and its first note says that it was transcribed mechanically.
`python3 scripts/state_rubi_rules.py --check` fails if there is a rule left to
state, or if a stated rule leaves out other points or branch cuts than
`BRANCH_CUTS` and `EXCLUDED_POINTS` in that script say (tests:
`python3 scripts/work/test_left_out.py`).

The core v2 constructs (docs/core-v2.md) state 1,535 rules that v1 could not.
New rules never go into a file that proofs import: a section that already has
rules gets a new statement module (`Stated2.lean`), and new rules get new
`Proofs<k>` modules of at most 25 rules.  How the constructs are read:

- `IntPart[u]` and `FracPart[u]` depend on how `u` is written.  They are stated
  as `k(u)` and `u - k(u)` with `k(u)` an integer, `k` a function metavariable,
  so the statement holds for every integer in place of RUBI's.
- `Coeff`, `Expon`, `PolynomialQuotient` and `PolynomialRemainder` are read on
  terms that the conditions make polynomials; a rule that applies them to a
  negative power is not stated.
- `Numerator` and `Denominator` are read on rational numbers; a rule whose
  conditions do not make the argument rational is not stated.
- `EqQ` between functions of `x` is read at every `x`; a rule that compares
  functions with poles is not stated, because the reading would exclude the
  instances RUBI applies it to.

A rule that needs non-integer powers (a literal exponent such as `1/2`, or a
`Not[IntegerQ]` condition on an exponent) is stated like any other and has a
`non-integer powers:` finding: under v1 its integrand is never defined, so a
v1 proof would be vacuous and its v1 domains stay unproved.  It is proved under
`fractional_powers/1`.

### Translation

The translation is the projection of the earlier transcriptions
(docs/integration.md, Encoding), with these additions:

| Rubi | OSR |
|---|---|
| `Not[IntegerQ[u]]` | `Cond.nint u`: `u` is defined and not an integer (`set1#notin` with `setname1#Z`) |
| `RationalQ[u]` | `Cond.rat u`: `u` is defined and rational (`set1#in` with `setname1#Q`) |
| `FractionQ[u]`, `HalfIntegerQ[u]` | `rat u` and `nint u`; `int (2 u)` and `nint u` |
| `IGeQ[n, k]`, `ILeQ[n, k]` | `int n` and `n ≥ k`, `k ≥ n` |
| `PosQ[u]`, `NegQ[u]` | `u > 0`, `0 > u` (`relation1#gt`), read on the values of the metavariables |
| `Asec[u]`, `Acsc[u]`, `Asech[u]`, `Acsch[u]` | `arccos(1/u)`, `arcsin(1/u)`, `arccosh(1/u)`, `arcsinh(1/u)` (Mathematica's definitions, as for `Acot`, `Acoth`) |
| `Rt[u, n]` | the principal root: `root(u, 2)` for `n = 2`, else `u^(1/n)` |
| `Simp`, `Simplify`, `Together`, `Cancel`, `Expand`, `ExpandToSum[u, x]`, `ExpandIntegrand[u, x]`, `SimplifyIntegrand` | their first argument |
| `Dist[u, v, x]`, `ExpandIntegrand[u, v, x]` | `u v` |
| `Unintegrable[u, x]`, `CannotIntegrate[u, x]` | the residual integral of `u` |
| `Subst[u, x, g]` (not an integral) | `u` with `x` replaced by `g`; its integrals become holes evaluated at `g` |
| `With[{q = e, …}, G]`, `Condition[G, c]` in the result | `G` with `q := e` substituted; `c` appended to the conditions |
| a metavariable in an `EqQ[v, e]` with `e` independent of `x` | declared independent, with an `independence:` finding |

The two new conditions are added to `Cond` with their meaning
(`Cond.Holds`, `CondF`), their decision on closed rational arithmetic
(`Cond.decide?`, with its soundness proof), substitution and export; the
registry gains `set1#notin` and `setname1#Q`.  No existing rule uses them, so
no existing record changes.  Each translation is recorded in a note of the
rule (`helpers:`, `roots:`, `local constants:`, `signs:`).

`PosQ` and `NegQ` test the sign of a number; Rubi also applies them to
symbolic terms, where they decide by the form of the term.  The v1 condition
keeps the numeric meaning only.  Over ℂ, `relation1#gt` holds between real
values, so these conditions restrict the parameters to real values there.

### Heuristic tests

Some conditions only steer Rubi's choice between equivalent rules by the form
of terms and have no fixed mathematical meaning: `SimplerQ`, `SumSimplerQ`,
`SimplerSqrtQ`, `NiceSqrtQ`, `SimplerIntegrandQ`, and comparisons of
`LeafCount`.  The convention: such a test is read as satisfied wherever it
occurs (under `Not` or `Or` too), so the rule is stated without it, and the
entry has a `heuristic:` finding that quotes the test.  The statement is then
at least as strong as Rubi's; a counterexample refutes the rule as Rubi
applies it only if it also passes the recorded test.

### Second batch

A second batch of readings was added later.  The first note of a rule stated
with it says so.

| Rubi | OSR |
|---|---|
| `LinearQ[v, x]` on a wildcard `v_` | `v` is read as `v0 + v1 x` with new metavariables `v0`, `v1` independent of `x` and the condition `v1 ≠ 0` (Rubi: `PolyQ[v, x, 1]`, degree 1 with a nonzero coefficient of `x`); `linear:` finding |
| `QuadraticQ[v, x]` on a wildcard `v_` | `v0 + v1 x + v2 x^2` with `v2 ≠ 0` and `v0 ≠ 0 ∨ v1 ≠ 0` (Rubi excludes monomials `c x^2`); `quadratic:` finding |
| `Coefficient[v, x, k]` of such a `v` | `vk`, or `0` above the degree |
| `D[u, x]` | the derivative of `u`, for `u` a polynomial in `x` over the `FreeQ` metavariables and the variables above; else unsupported |
| `EqQ[u, w]`, `NeQ[u, w]` with `u` or `w` depending on `x` through such a `v` | compared coefficient by coefficient as polynomials in `x` (every coefficient equal; some coefficient different); `identity:` finding |
| `LinearMatchQ`, `QuadraticMatchQ` | form tests (is the term already written as `a + b x`?), read as satisfied like the heuristic tests; `form tests:` finding |
| `TrueQ[$UseGamma]` | a user setting that only picks between equivalent result forms, read as satisfied under `Not` too; `option:` finding |

`LinearQ` and `QuadraticQ` are read on values: the integrand and the result
depend on `v` only through its value, and every `v` they accept has such a
value, so the statement covers every instance Rubi applies the rule to.  A
`LinearQ` on anything but a plain wildcard (a compound term, a wildcard with a
default or head, one also in `FreeQ`) stays unsupported.

### Structural tests

`scripts/rubi_shapes.py` reads Rubi's tests of the form of an integrand as the
mathematical property the rule relies on.  A rule is read this way only if it
cannot be stated otherwise, so rules stated before are unchanged.

| Rubi | OSR | Compared with Rubi |
|---|---|---|
| `FreeFactors[v, x]`, `NonfreeFactors[v, x]` | a constant `c` (a function metavariable of the term's parameters) with `c ≠ 0`, and `v/c`; `free factor:` finding | more general: every nonzero constant, not only the factor Rubi takes out |
| `PolyQ[Pq, x^n]` and `SubstFor[x^n, Pq, x]` | `Pq` is `p(x^n)` with `rubi1#PolyQ[p]`, and the second term is `p(x)`; `polynomial in a power:` finding | the same where `x^n` is defined |
| `BinomialQ[u, x]`, `TrinomialQ`, `GeneralizedTrinomialQ` | `u` is `u0 + u1 x^un` (`+ u2 x^(2 un)`, …) with new parameters, and `u1 ≠ 0`, `un ≠ 0` (`u2`, `uq` too); `shape:` finding | at least as general |
| `FunctionOfQ[v, u, x]` and `SubstFor[w, v, u, x]` | `u` is `g(v)`, `g` a function metavariable, and the second term is `w g(x)`; `function of a term:` finding | more general: any function `g` with any domain |
| `FunctionOfTrig[u, x]` | the linear term `e + f x` with `f ≠ 0`; `linear argument:` finding | the same over ℂ |
| `PolyQ`, `LinearQ`, `…MatchQ`, `FunctionOfExponentialQ` where the identity does not need them | dropped; `syntactic:` finding | more general |
| `ReplaceAll[u, x -> t]` | `u` with `t` for `x`; `replacement:` finding | the same |
| `Sum[t, {k, a, b}]`, `GCD[m, n]` | the heads `arith1#sum` (`OSR/Heads/Sum`) and `arith1#gcd` (`OSR/Heads/GCD`) | the same |
| `Integral[u, x]` | the residual integral of `u`, as for `Unintegrable` | the same |

Where a reading is more general, a counterexample refutes Rubi's rule only if
it also passes Rubi's test; the finding of each rule says so.

A rule that matches any integrand and only rewrites it with one of Rubi's
programs (`IntSum`, `DeactivateTrig`, `TrigSimplify`, `NormalizeIntegrand`)
makes no claim about particular functions.  `data/not-migrated.tsv` gives it a
reason starting `not applicable`, and it has that status in both domains.

#### Further readings

`scripts/rubi_readings.py` reads more of Rubi's tests and programs, again only
for rules that cannot be stated otherwise.  Conditions on functions of `x` are
the predicate heads of `OSR/Heads/Comparison`; they speak about every point
where the functions are defined.

| Rubi | OSR | Compared with Rubi |
|---|---|---|
| `EqQ[u, w]`, `NeQ[u, w]` between functions | `osr1#agree`, `osr1#apart`: equal, or different, wherever both are defined | `EqQ`: at least as general. `NeQ`: Rubi compares the terms; where the difference is 0 on an interval Rubi's result divides by 0, so the condition is a correction |
| `PiecewiseLinearQ[u, x]` | `osr1#piecewiseLinear`: one nonzero constant is the derivative | the same |
| `PosQ[c]`, `NegQ[c]` for a piecewise constant `c` | `osr1#above` | sign on values |
| `DerivativeDivides[y, u, x]`, a quotient tested with `FreeQ` | `u = q y'` with a constant `q`; the integrand contains `D[y, x]` | the same |
| `RemoveContent[u, x]` in `Log` | `Log[k u]`, `k` any nonzero constant | more general |
| `RationalFunctionQ[u, x]` | `u` is a quotient of two polynomial metavariables | the same |
| `F_` with `TrigQ[F]`, `MemberQ[{…}, F]`, … | a function metavariable | more general: any function |
| `Rt[u, n]` with a symbolic `n` | a constant `r` with `r^n = u` | more general: any root |
| `Numerator`, `Denominator` of `Rt[a/b, n]` | constants `r`, `s` with `s ≠ 0` and `r/s` that root | more general: any way to write the quotient |
| `Denominator[p]` of a parameter | a constant `k ≠ 0`, which is `rubi1#Denominator[p]` if `p` is rational | more general |
| `IntPart[p]`, `FracPart[p]` | an integer `k` and `p - k` | more general: any integer |
| `Mod[m, n]` | an integer `r` with `0 ≤ r < n` and `(m - r)/n` an integer | the same |
| `Sum[Int[f, x], {k, a, b}]` | the residual integral of the sum | the same: the sum is finite |
| `(-1)^z` | `exp(i π z)` | the same, over ℂ |
| `Sign[b]` | `b/abs(b)` | the same for `b ≠ 0` |
| `Binomial[n, k]` | `combinat1#binomial` (`OSR/Heads/Binomial`) for natural numbers | the same where it occurs |
| `PolynomialQuotient` and `PolynomialRemainder` of a function that is not a polynomial | the remainder as constants or a polynomial `S`, the quotient as `(u - S)/v` | more general: any `S` of that degree |
| `Or` with many cases | its normal form without repeated and implied clauses, up to 48 clauses | the same |

Some forms are lost in the converted list (`UnknownHead` for a derivative) or
hidden in a program of a rule.  `scripts/rubi_restated.py` writes those rules
out by hand from Rubi's source, each with a reason (`restated:` finding).  Where
Rubi's rule has a slip and the correct rule is clear (a missing `FreeQ`, a
symbol the pattern does not bind), the correct rule is stated, with a
`correction:` finding.

#### Nonzero conditions

Mathematica evaluates `0 u` to `0`, `u^0` to `1`, and `0 + u` to `u` before Rubi
sees the integrand, so some wildcards of a pattern never stand for 0.  Every rule
that `scripts/state_rubi_rules.py` states has the condition `v ≠ 0` for each such
parameter `v`, unless its other conditions already exclude 0 (`nonzero:`
finding).  The older rules got the same conditions from `scripts/nonzero`:
`plan.py` lists what changes for each rule, and `apply.py` edits the Lean files.
Rules that were already proved without the conditions keep that stronger
statement.  Where a variant had conditions that follow from the new ones, its
proof is now also the proof of the rule, through
`OSR/Toolkit/WeakerConditions.lean`.  Counterexamples that use an excluded value
are gone.
`MatchQ` and `ReplaceList` decide, for each place in a pattern:

| Place | Example | Can be 0 |
|---|---|---|
| factor | `b_.*x^n_`, `sin[e_. + f_.*x]`, `Pq_*(a_ + b_.*x)^p_` | no: the term disappears |
| exponent | `x^n_.`, `(a_ + b_.*x)^p_`, `x^(2 n_)` | no: the power becomes 1 |
| term without a default | `a_ + b_.*x` | no: the sum disappears |
| term with a default | `a_. + b_.*x`, `x^(m_. - 1)` | yes: the default is 0 |
| base of a power | `F_^(c_.*x)`, `a_^n_` | yes: `0^x` stays as it is; but it cannot be 1, because `1^u` becomes `1`, so the condition is `F ≠ 1` |

For a polynomial `Pq` that is a factor, the condition (its leading coefficient
is not 0) is added where the rule uses the degree of `Pq`.  A coefficient that
is 0 but not written as 0, such as `Sqrt[2] Sqrt[3] - Sqrt[6]`, can match in
Rubi; the statement leaves such an instance out.

A rule can also leave instances to one that Rubi tries first.  `EARLIER_RULES`
in `scripts/state_rubi_rules.py` lists those rules by hand, with the condition
and the earlier rule (`earlier rule:` finding).  So 4.1.7 #12 has `a + b ≠ 0`,
because 4.1.7 #7 takes the instances with `a + b = 0`.

Mathematica can also rewrite the integrand before Rubi sees it.  `EVALUATED_FIRST`
in the same script lists the condition this leaves to a rule (`evaluation:`
finding).  So 8.10 #3 has `n ∉ ℤ or n ≥ 0`, because Mathematica writes
`BesselJ[-2, x]` as `BesselJ[2, x]`.

A rule that holds except at isolated points leaves these out in the open.
`EXCLUDED_POINTS` in `scripts/state_rubi_rules.py` lists the expressions whose
zeros are left out, and why; they become `CRule.excluded` (docs/core-v2.md,
"Excluded points") and a `points left out:` finding.  So 8.4 #13 is stated where
`c + d x ≠ 0`: integration by parts leaves `Sin[c + d x]/(c + d x)` in its
residual integral.  An exclusion never covers a region: the statement also says
that the points left out are isolated.

### Rules that cannot be stated

A rule that uses a function OSR has no semantics for (the functions that have
one are in `OSR/Heads/`), or that replaces a term inside a finished
antiderivative (`Subst` for another term than `x`, in 3.2.2 #15 and 3.3 #50) is
not stated.  `HypergeometricPFQ` has a meaning if it has no
more upper than lower parameters, where its series converges everywhere; for
the others Mathlib has the series inside its disc of convergence, but not the
analytic continuation.  One kind of ₃F₂ has a meaning too: with the parameters
`1, s, s; s + 1/2, s + 1`, which RUBI uses for inverse sines and cosines, it is an
integral, continued to all `z` off the cut `[1, ∞)`, and equal to the series for
`|z| < 1` (`OSR/Toolkit/Hypergeometric3F2.lean`).  `Hypergeometric2F1[a, b, c, z]` has a meaning for `c = b + 1` or
`c = a + 1`, which covers every rule with it that Rubi has; there
it is an integral along the segment from 0 to `z`, continued to all `z` off the
cut `[1, ∞)` (`OSR/Toolkit/Hypergeometric2F1.lean`).  In the same way
`AppellF1[a, b₁, b₂, c, x, y]` has a meaning for `c = a + 1`
(`OSR/Toolkit/AppellF1.lean`).

A rule whose conditions contain `PosQ`, `NegQ`, or a negated comparison such as
`Not[GtQ[a, 0]]` waits.  Rubi also accepts these tests for a symbol whose sign it
does not know, so a condition on the values would be narrower than the rule.  How
to state them is not decided yet; the reason in `data/not-migrated.tsv` names
`undecided test`.  Rules stated earlier with such a test keep their conditions.

A rule that is not stated is listed in
`data/not-migrated.tsv`, with a reason starting `unsupported` that names
the missing symbol, and the status inventory gives it the status
"unsupported" in both domains.

### Numeric screen

[`scripts/screen_rubi_rules.py`](../scripts/screen_rubi_rules.py) checks the
mechanically stated rules numerically, to say where a proof or a
counterexample is worth looking for first.  For each rule and each domain it
samples values of the metavariables that satisfy the conditions (small
rationals, the degenerate values 0, ±1 and ±2, and solutions of the `eq`
conditions), reads powers as `fractional_powers/1` does, replaces each
residual integral by a function with the right derivative, and compares the
derivative of the result (central differences with Richardson extrapolation)
with the integrand.  A rule is *likely false* if a sampled point meets the
conditions, the integrand is defined there, and the result or a residual
integrand is undefined or has the wrong derivative; *likely true* if ten
points match.  These are not statuses: only a Lean proof or counterexample
changes a rule's status.  It writes `screen.json`, `likely-false.txt` and
`likely-true.txt` to `<export>/screen` (`python3 scripts/screen_rubi_rules.py
generated`).  On the rules that already had a proof or a counterexample, it
flags 2 of 96 proved rules over ℝ (both proved in v1 only, at points with
non-integer exponents) and finds 217 of 304 refuted ones.
