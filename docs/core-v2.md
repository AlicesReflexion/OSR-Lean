# OSR core v2: design (phase 1, for approval)

Status: design and prototype only. Nothing in `OSR/` changes until the
design is approved. Prototype: `CoreV2Proto/` (a separate Lake library,
built on the current core, no library rebuild). Branch `core-language-v2`,
from fork main cd398a4.

Core v2 is one coordinated change to OSR's core. It costs one full library
rebuild, for us and for every contributor. It contains:

- the language additions that make about 2,800 of the 3,015 unsupported
  rules statable (sections 1 to 6);
- the narrowed Mathlib import (section 7);
- the move to section-based modules and mechanical names (section 8).

## 0. Summary of the mechanism

Every new construct uses **one general mechanism**: open symbols whose
meaning is written in a separate module, and a statement that holds for
every interpretation giving those symbols their registered meaning.

| Addition | Where | What it is |
|---|---|---|
| `Expr.head s args` | core | a head (function symbol) applied to values; its meaning comes from a head module |
| `Expr.fn f args` | core | a **function metavariable**: Rubi `F_[…]`, or a wildcard `u_` that depends on `x` (`fn "u" [x]`) |
| `Expr.bind s x bodies args` | core | a head applied to functions of the bound variable (`PolynomialQuotient[P, Q, x]`, `Coeff[P, x, k]`, `D[u, x]`, `Sum`) |
| `Cond.pred s x bodies args` | core | a predicate head (`PolyQ[P, x]`, functional `EqQ`, compound `FreeQ`) |
| `Cond.nrat a` | core | `Not[RationalQ[a]]`, read on values like the existing `nint` |
| `Cond.defined a` | core | `a` has a value; nothing is said about which |
| `CRule.excluded`, `CRule.offCutReal`, `CRule.offCutComplex` | core | points the rule leaves out: isolated zeros, and branch cuts |
| `Interp.ext : Ext α` | core | the open part of an interpretation (one field, default "nothing interpreted") |
| `HeadSem`, `Meaning` | core | the type of a head's meaning (value and domain per domain, or a predicate) |
| `OSR/Heads/<Name>.lean` | one per head | the meaning of one head, importing only the Mathlib it needs |
| `CRule.HoldsX`, `CRule.HoldsFX` | core | the v2 statement: `Supported hs ∧ ∀ E, E.Admits hs → <the v1 shape statement under Interp.withExt E>` (and the same with `fractional_powers/1`) |
| `Shape.antiderivShared` | core | residual integrals that can be used several times and can appear inside later residual integrands (Rubi's `With[{u = IntHide[…]}, …]`) |
| witness metavariables (`CRule.witnesses`) | core | Rubi helpers with no value semantics (`IntPart`, `FracPart`, `FreeFactors`) become universally quantified metavariables that satisfy a **contract** |

Why this shape:

- **Existing statements and proofs keep their meaning.** v1 constructors,
  `eval`, `Defined`, `Interp.real` and `CRule.Holds` / `HoldsF` are
  unchanged. A rule that uses no new construct is proved exactly as today.
  The three new `Expr` constructors add cases to `eval`, `Defined`, `evalF`,
  `DefinedF`, the export, `vars` and `symbols`, and to the engine lemmas
  (`eval_congr`, `defined_congr`, `eval_rename`, OM faithfulness). No
  rule proof does case analysis on `Expr`, so no rule proof changes.
- **Not vacuous.** `Supported hs` requires that the listed symbols are
  distinct and that each has a meaning in the domain. `admits_nonempty`
  (proved in the prototype) shows that some extension admits them, so
  `∀ E, E.Admits hs → …` can never hold vacuously.
- **Not exploitable.** For a rule whose expressions contain a new
  constructor, the exporter refuses `Holds`/`HoldsF` proofs and
  counterexamples. Under the v1 `Interp.real`, every open construct is
  undefined, so such a proof would be vacuous, or a counterexample
  meaningless. The exporter also checks that every head symbol of the rule
  is listed in `hs`, and that each listed `HeadSem` is the constant
  registered for its symbol (the `@[osr_head]` attribute: one per symbol).
- **Function metavariables are free.** `E` is quantified, and nothing
  constrains `E.fn`, so a theorem about `fn "u" [x]` holds for every
  function `u` with every domain. A counterexample may choose `u`, because
  the rule claims all of them.

## 1. Syntactic predicates

Rubi's predicates inspect how a term is written. OSR states rules about
values. Each predicate gets a **meaning on values** in one of four ways. In
every case, the statement covers every instance Rubi applies the rule to:
Rubi's test implies the meaning (soundness obligation, reviewed per head
like a registry mapping).

| Reading | Meaning | Predicates |
|---|---|---|
| **Shape** | the predicate fixes the form of a wildcard; the generator replaces it by that form with new metavariables (as `LinearQ`/`QuadraticQ` already are) | `BinomialQ[u, x]` → `a + b x^n`; `TrinomialQ` → `a + b x^n + c x^(2n)`; `PowerQ`, `MonomialQ`, `LinearPairQ`, `QuotientOfLinearsQ`, `PowerOfLinearQ` |
| **Predicate head** (`Cond.pred`) | a property of the function of `x` the wildcard denotes | `PolyQ[u, x]`, `PolynomialQ[u, x]`: a polynomial function; `PolyQ[u, x, n]`: polynomial of degree `n`; `RationalFunctionQ[u, x]`: quotient of polynomial functions, defined off the zeros of the denominator; compound `FreeQ[e, x]`: `e` is constant in `x` on its domain; `EqQ`/`NeQ` between terms in `x`: equal (not equal) as functions (`osr1#identity`) |
| **Value condition** (`Cond`, or a head in a `Cond`) | a property of the value | `Not[RationalQ[m]]` → `Cond.nrat`; `Denominator[m]`, `Numerator[m]`: heads defined where the value is rational (the prototype has `Denominator`); `IntegerPart`, `FractionalPart`, `Floor`, `Mod`, `GCD`, `Sign`, `OddQ`, `Divides`, `PerfectSquareQ`: heads on values |
| **Inlined definition** | Rubi defines the predicate as a Boolean combination of numeric tests; the generator expands Rubi's definition into ordinary conditions | `IntBinomialQ`, `IntQuadraticQ`, `IntLinearQ`, `BinomialDegree`, `GeneralizedBinomialQ`/`TrinomialQ`. This needs Rubi's `IntegrationUtilityFunctions.m` at the pinned commit to be vendored (MIT, like the rules) |
| **Guard, read as satisfied** | the test only steers Rubi between rules and implies nothing about values; dropping it states a **stronger** rule (as `heuristic:` findings do today) | `Not[MatchQ[…]]`, `Not[SumQ]`, `NonsumQ`, `InverseFunctionFreeQ`, `FalseQ[…]` (a helper failing), `Known*IntegrandQ`, `InertTrigFreeQ`, `ComplexFreeQ`, `CalculusFreeQ`, `IntegralFreeQ`, `PiecewiseLinearQ`, `AlgebraicFunctionQ` |

A guard read as satisfied is recorded in a new finding, `syntactic:`, with
the Rubi text. A refutation of such a rule refutes Rubi's rule only if the
counterexample also passes the guard, as for `heuristic:` today.

**Not[RationalQ]: a decision for you.** Reading it on values (`Cond.nrat`)
is consistent with how v1 already reads `Not[IntegerQ]` (`nint`). But a
symbolic `m` passes Rubi's test whatever value it later takes. One rule
(9.1 #7: `Not[RationalQ[p]]` and `RationalQ[Simplify[p]]`) has conditions
that are unsatisfiable on values. Recommendation: read on values; the
generator detects unsatisfiable conditions (below) and reads the test as a
guard in those cases.

**Witness metavariables** cover helpers whose value depends on how a term
is written. `IntPart[p]` and `FracPart[p]` become a new metavariable `k`
with the contract `int k`, and `FracPart[p]` is `p - k`. The rule is
stated for **every** integer `k`. Rubi's choice is one instance, so the
proof covers it whatever the syntax was. Similarly, for
`FreeFactors[u, x]`/`NonfreeFactors[u, x]` there are witnesses `c` and
`w(x)` with `c` constant in `x` and `u(x) = c·w(x)` (an `identity`
predicate). `CRule.witnesses` lists them. Well-formedness lets them occur
outside the pattern. The engine computes them when it applies a rule (Rubi's
own definition), and each contract has a **totality theorem** proved once:
for every input some witness exists (`k = 0`; `c = 1, w = u`). Without it,
a statement could be vacuous for some inputs.

**`F_` and wildcards that depend on `x`** are function metavariables.
Today the generator restricts such a wildcard to constants (an `eq_extra`
finding). In v2 the generator states it as `fn "u" [x]`, which gives a
stronger and more faithful statement. Existing stated rules keep their
restricted statements. The newly expressible rules use the function form.
`D[u, x]` of a function metavariable is the binder head `calculus1#diff`,
defined where `u` is differentiable.

**Non-vacuity of conditions, new tooling.** For each stated rule, the
generator searches for an assignment that satisfies the conditions
(numerically, as the existing screen does). If it finds none, it adds the
finding `conditions: none found` to the rule. CI lists such rules.

**How proofs use them.** `hE : E.Admits hs` gives, per head, the equation
of its meaning (`E.Gives`). A proof rewrites with it: `simp only [hP] at
hpoly` turns `E.pred polyQ …` into `IsPoly …`. A thin tactic,
`osr_heads`, will do this automatically from `hE`.

## 2. Polynomial schemas

A polynomial wildcard `Px_` with `PolyQ[Px, x]` becomes `fn "Px" [x]` with
the condition `Cond.pred rubi1#PolyQ "x" [fn "Px" [x]] []`, meaning "a
polynomial function, defined everywhere". The statement quantifies over all
`E`, and so over all polynomials of every degree: **one theorem covers every
degree**. The polynomial helpers are binder heads in `OSR/Heads/Polynomial`,
built on Mathlib's `Polynomial` (unique over an infinite field, by
`Polynomial.funext`):

| Rubi | v2 | Meaning |
|---|---|---|
| `PolynomialQuotient[P, Q, x]` | `bind rubi1#PolynomialQuotient x [P, Q] [x]` | `(p / q).eval x`; defined when both are polynomials and `q ≠ 0` |
| `PolynomialRemainder[P, Q, x]` | `bind …PolynomialRemainder …` | `(p % q).eval x`; same domain |
| `Coeff[P, x, k]` | `bind …Coeff x [P] [k]` | `p.coeff k`; defined for a natural `k` |
| `Expon[P, x]` | `bind …Expon x [P] []` | `p.natDegree` |
| `Sum[t, {k, a, b}]` | `bind arith1#sum k [t] [a, b]` | the finite sum over the integers `k` with `a ≤ k ≤ b`; defined when `a` is an integer, `b` a rational number, and every term is defined. Exported as `sum(integer_interval(a, b), λk. t)`, the form of the CDs `arith1` and `interval1` |
| `EqQ[R, 0]` with `R` in `x` | `pred osr1#identity x [R, 0] []` | equal as functions |

Proved in the prototype: Rubi 1.1.1.5 #3 (below) for every polynomial
`Px`, as Rubi states it. The degenerate divisor `a = b = 0` needs no added
condition: the remainder is undefined there, so the condition
`EqQ[PolynomialRemainder[…], 0]` fails.

## 3. Sharing and local constants

- `With[{u = IntHide[f, x]}, … u … Int[… u …, x]]` (integration by parts,
  270 rules): **one** residual integral `I1` is used several times and
  inside a later residual integrand. The new shape
  `Shape.antiderivShared` has the statement `AntiderivSharedHolds`. It is
  v1's `AntiderivRecHolds` with residual integrands that may mention
  earlier holes: for every choice of `Φ` with `Φ_i' = H_i(t)` (where `H_i`
  reads earlier holes through `Φ`) at `t`, the result has derivative `F(t)`.
  Definedness of each `H_i` near `t` moves inside the `∀ Φ`, because it may
  depend on earlier holes. The statement is pointwise, as in v1, so it is
  never vacuous: affine `Φ_i` chosen one after another always satisfy the
  hypotheses. `IntHide` is read as `Int` (eager versus lazy evaluation has
  no meaning on values).
- `Module[{q = e}, …]` and `With` below the top of the result (132 rules):
  the generator substitutes, as it already does for a top-level `With`.
  This needs no core change. A local that binds an antiderivative goes
  through `antiderivShared`. Locals followed by `Condition[…, FreeQ[c, x]]`
  give a compound-`FreeQ` predicate on the substituted term.
  `CompoundExpression` and uninitialized locals stay unsupported (about 20
  rules).

### Excluded points

Some rules fail only at isolated points. Integration by parts of
`SinIntegral[c + d x]` leaves the integrand `Sin[c + d x]/(c + d x)`, which has
no value where `c + d x = 0`, although the original integrand does. Such a rule
lists the expressions whose zeros it leaves out, in the open:
`CRule.excluded := [c + d x]`. `HoldsX` and `HoldsFX` then say two things:

1. the ordinary statement holds at every `t` near which `c + d x` is defined and
   not `0` (`away`, `antiderivRecHoldsF_away`);
2. the points left out are isolated (`ExcludedIsolated`): wherever the integrand
   is defined near `t`, every other point near `t` is covered. An exclusion that
   hides a region makes the rule false, not weaker, and a rule that excludes
   everything can't be proved. For `c + d x` this needs the condition `d ≠ 0`.

With `excluded = []` the statement is the ordinary one, by definition. The v1
statements (`Holds`, `HoldsF`) ignore `excluded`, so the exporter refuses them
for such a rule. It exports each expression as the condition
`osr1#away_from_zeros(λx. e)`: a consumer that doesn't know it can't decide it, and
so must not apply the rule. The exporter also writes the finding `excluded points:`,
and the status page shows `where c + d x ≠ 0` next to the rule. Must-fail tests:
`OSRTest/ExcludedPoints.lean`.

### Branch cuts

Many results contain a function with a branch cut where the integrand has a value.
`ln(x)` is an antiderivative of `1/x`, but for `x < 0` it has no value over ℝ,
and over ℂ it has no derivative there. `PolyLog[2, c x]` has a cut where `c x`
is in `[1, ∞)`. These points are not isolated, so `excluded` can't leave them
out. Such a rule lists the expressions that have to stay off the cut `(-∞, 0]`,
in the open and for each domain: `offCutReal := [x]` and `offCutComplex := [x]`,
or `[1 - c x]`. The two lists can differ: `arctan` has a branch cut over ℂ only.
A domain with an empty list has the ordinary statement, by definition.

An expression is *off the cut* where it is defined and is neither `0` nor a
negative real number: over ℝ it is positive, and over ℂ it lies in the slit plane
`ℂ \ (-∞, 0]`. Those are the points where every power of it has a value, which is
how the statement says it (`cutAway` adds `0 e^(1/2)` to the integrand).
`HoldsFX` then says two things:

1. the ordinary statement holds at every `t` near which the integrand is defined
   and every listed expression is off the cut;
2. enough is left:
   - over ℂ (`CutThin`), for every choice of the parameters that the conditions
     allow, the points left out contain no open region: near every point where the
     integrand is defined there are covered points as close as one likes;
   - over ℝ (`CutCovers`) a cut is an interval, so that would be false. Instead,
     for every allowed choice of the parameters for which the integrand is defined
     on some open interval, some open interval is covered.

So an exclusion that covers everything is refuted in both domains, and over ℂ one
that hides a region is refuted too (`OSRTest/BranchCuts.lean`). A rule that is
wrong off the cut is false, as before. Over ℝ part 2 doesn't bound how much is
left out, so the page has to say it: a rule proved this way over ℝ has the status
"proved on part of the domain", unless the stronger guard of ℂ is proved over ℝ too
(see below). Over ℂ it counts as proved, like a rule with isolated points left out. Next to the rule the page shows
`over ℝ where x > 0` and `over ℂ where x is not 0 or a negative real number`.

**Over ℝ, points that contain no interval.** Some rules leave out less than an interval over ℝ. For
`arcsin(u(x))` with a differentiable `u` that is constant near no point, only the points with `u = ±1` are
left out. That set contains no interval, but its points need not be isolated: they can have accumulation
points, as for `u = 1 - x^4 sin(1/x)^2` at `0`. So `excluded` can't state it, and asking for isolated points
would add a condition that the formula doesn't need. For such a rule a second theorem,
`<rule>_offCutThin_real : <rule>.OffCutThinReal <rule>.heads` (`OSR/Toolkit/OffCutThin.lean`), proves
`CutThin` over ℝ, which is the guard that `HoldsFX` has over ℂ. The exporter finds it by its name, checks its
exact type and its axioms, and then writes the condition as `osr1#off_cut_real_thin(λx. e)` instead of
`osr1#off_cut_real(λx. e)` (a provisional name). A consumer still must not use the rule at the points left
out, and the page still shows them. The rule then counts over ℝ as it would over ℂ: "fully proved", or "only
with an extra condition" if it has one.

**No point with a value of both sides over ℝ.** For some rules, no point has a real value of the integrand and
also of the result and every integrand that remains: `arccoth(a x)` on one side and `arctanh(a x)` on the other,
for example. Such a rule can't be used over ℝ, and no further condition on its parameters helps. A theorem
`<rule>_no_common_real_domain : <rule>.NoCommonRealDomain <heads>` (`OSR/Toolkit/NoCommonDomain.lean`; `<heads>`
is `[]` for a v1 rule) and a row with the reason in `data/no-common-domain.tsv` make it not applicable over ℝ
instead of refuted. The exporter requires both or neither, checks the theorem's exact type and axioms, refuses
a proof over ℝ, and doesn't export a counterexample over ℝ. Don't list a rule if the same formula holds over ℝ
in another real form: state that form as a variant. Don't list one that meets the criterion only
because a test such as `Not[GtQ[a, 0]]` is read as `a ≤ 0`: RUBI also uses it when the sign of `a` is undecided.

What to list, and what to write in the note:

- List the weakest exclusion that is true. If the formula holds on a part of the
  cut, keep that part: for example, a power needs its base off the cut only if
  the exponent is not an integer.
- If the formula also fails at points off the cut, the rule is still false. Leave
  it unproved.
- Say "exactly" only if the formula fails, or has no value, at the points left
  out, and say whether that was proved in Lean or checked numerically.

Only `HoldsFX` reads the fields. The exporter writes each expression as the
condition `osr1#off_cut_real(λx. e)`, `osr1#off_cut_real_thin(λx. e)`, or `osr1#off_cut_complex(λx. e)`, which
restricts the use of the rule over that domain: a consumer that doesn't know it
can't decide it, and so must not apply the rule. It also writes the findings `branch cut over R:` and
`branch cut over C:`.

The lemmas for proofs are in `OSR/Toolkit/BranchCuts.lean`. `cutThin_within` proves
part 2 over ℂ from "each listed expression occurs in the integrand and isn't
locally constant". Most results have their cuts from `ln` and `arctan` only.
For them `holdsFX_offCut` in `OSR/Toolkit/BranchCutLogarithm.lean` takes the
proof that the rule already has over ℝ, if that proof is written for any
interpretation with the usual laws (`LogCalc`, `ArctanCalc`, `PolyLogCalc`), and
gives the statement over ℂ off the cuts. `holdsFX_offCut_away` in
`OSR/Toolkit/BranchCutPoints.lean` does the same for a rule that also leaves out isolated points.

**Rules with a function `u`.** If the argument of `ln` is an arbitrary function `u`, a constant `u = -1`
is on the cut everywhere, and the guards rightly reject the rule. Such a rule is stated as a variant with
two more conditions, `osr1#differentiable[u]` and `osr1#nonconstant[u]`: `u` is not constant near any point
near which it is defined (`OSR/Heads/Nonconstant`). Both are written on `u + 0 g`, where `g` has a value
where the integrand has one (`onFunctions`): that is `u`, and nothing is asked of `u` at the other points. It speaks of every open set, because `max(0, x) - 1` is
constant on a part of the line only. The guards then follow: over ℂ a differentiable `u` that is not
constant has a nonzero derivative at the other points near each point (`Varies.of_nonconstant`); over ℝ
`frequently_mem_Ioo` and `frequently_lt` give an interval that remains (`OSR/Toolkit/Nonconstant`). The
condition is sufficient, not necessary: the rule also holds for a constant `u` whose value is not left out.

**Rules that integrate `u(y)` for a function `y` of `x`.** RUBI's rule for `∫ (f' g + f g') u(f g) dx` gives
`∫ u(t) dt` at `t = f g`. The integrand can have values at points where `u` has none beside `f g`: with
`u(y) = √y` and `f g = x²` at `x = 0`, the integral on the right has no value for `y < 0`, so there is no
antiderivative near `y = 0`. The condition is `osr1#defined_near[u, y]`
(`OSR/Heads/DomainConditions`; like `osr1#defined` our convention, with an exact definition): near a point near which
`u(y(x))` has values, `u` has values near `y(x)`. If powers of `f` and `g` occur, the condition can't name `y`,
because predicates read integer exponents only. There it is `osr1#open_domain[u]`, `u` is defined near every
point where it is defined, or the derivative of `y` is not 0 (`osr1#apart`), which implies the same
(`OSR/Toolkit/SubstitutionDomain`).

### The condition "has a value"

`Cond.defined a` (`osr1#defined(a)`) says that `a` is defined, and nothing about
its value. A rule needs it where a parameter term must have a value, but the
integrand doesn't already force it, such as `ln(F)` for a parameter `F`. Writing
`a = a` instead means the same in Lean, but a reader of the export would simplify
that to true. In the extension `fractional_powers/1` it is read with the
definedness of that extension. The reference rewriter decides it only for closed
rational terms: `1/2` has a value, and for `1/0` it doesn't decide.

## 4. The imaginary unit

`ImaginaryI` is the head `nums1#i` with no arguments
(`OSR/Heads/ImaginaryUnit`). It means `Complex.I` over ℂ and has **no real
meaning**, so a rule that uses it is supported over ℂ only. `Complex[a, b]`
becomes `a + b·i`. This states 228 rules, provable over ℂ.

Option, for a later decision: many of these rules are real identities
written through complex intermediates, such as `ArcTan` as a difference of
logarithms. A versioned extension `real_line/1`, like `fractional_powers/1`,
would state them over ℝ for a real variable and real parameters, with
complex values: `HasDerivAt (fun v : ℝ => evalC G v) (evalC F t) t`. This
needs no core change, and would make these rules provable "over ℝ". It is
not part of core v2.

## 5. Rubi's expansion helpers

`ExpandTrig[u, x]`, `ExpandTrig[u, v, x]`, `ExpandTrigReduce[…]`,
`ExpandTrigToExp`, `TrigExpand`, `ActivateTrig`, `DeactivateTrig`,
`ExpandLinearProduct`, `Factor` and `NormalizePowerOfLinear` all **preserve
value**. Each is read as the value it computes (`u`, or `u·v`), like
`ExpandIntegrand` today, with an `expansion:` finding. A rule
`Int[F] → Int[ExpandTrig[F]]` then states `∫F = ∫F`. It is true and proved
by one generic lemma (`antiderivRec_self`). Its mathematical content is in
Rubi's expansion, which is a rewrite system, not an integration rule.
Certifying the expansions is separate work for the Trigonometry or Algebra
rule sets, and is not part of v2. Rubi's `Simp`/`Dist` precedent covers
this reading.

## 6. Modular semantics

- `Interp` gets one field, `ext : Ext α`, which defaults to "nothing
  interpreted". The v1 heads (`Op1`, `Op2`, `Const`) stay in the core: moving
  them would change every existing statement.
- A **new head** is a `HeadSem` value in `OSR/Heads/<Name>.lean`, tagged
  `@[osr_head]`. It imports only the core and the Mathlib files its meaning
  needs (the prototype `Heads/Gamma.lean` imports
  `Mathlib.Analysis.SpecialFunctions.Gamma.Basic` only). Adding it changes no
  core module and rebuilds nothing else.
- **Dispatch** goes through the interpretation, not a monolith:
  `eval (.head s args) = I.ext.head s (args.map eval)`. A rule's statement
  `HoldsX hs r d` names the head meanings it uses (`hs`), and
  `E.Admits hs` pins them. A certificate for a rule therefore loads the
  core, the rule's section module and the head modules in `hs`, and nothing
  else.
- **Registry and assurance:** each `@[osr_head]` declaration carries the
  data of today's `Interpretation` (OpenMath symbol, assurance, definedness
  prose, obligations). The exporter collects the attribute instead of the
  hand list in `Semantics.lean`. Uniqueness per symbol is checked.
- **Special functions** (about 585 rules: PolyLog, ProductLog, Elliptic,
  Fresnel, Erf/Erfi/Erfc, Gamma, CosIntegral, Hypergeometric2F1, …) are
  unblocked by the mechanism, one module per head. Their definitions
  (often as integrals, where Mathlib lacks them) are separate later work and
  are not part of v2. Gamma and LogGamma exist in Mathlib and could come
  first.

`Expr` is a nested inductive (`List Expr`), so `deriving DecidableEq` fails.
The prototype writes `DecidableEq` by mutual structural recursion (about 50
lines) and checks it with `decide`.

## 7. Narrowing `import Mathlib`

`OSR/Registry.lean` imports about 12 Mathlib modules instead of all of
Mathlib (`~/ws/osr-certbench/CertBench/narrow/registry_narrow.txt`). That
halves the per-process cost (6.6 → 2.9 s CPU, 3.0 → 1.3 GB, measured).
The floor stays at about 2,600 Mathlib modules for v1 rules, because
`Interp.complex` needs complex arctan and the other v1 heads. Rules that use
only new heads in later work could go lower.

Migration, from the blast report (`blast_report.txt`, 173 modules):

| Cause | Modules | Fix |
|---|---|---|
| `Real.pi_gt_three`/`pi_lt_d2` (`Mathlib.Analysis.Real.Pi.Bounds`) | 145 (mostly `Handoff/Lp53Ref*`, `Lp60Cx*`, `Lp61Cx*`, generated outside this repository by the upstream author's transport tool) | add the import to the few root modules (`Lp53RefR*`) that the others import; with section-based modules (section 8) it goes into the section's proofs module, written by the rename script |
| `Trigonometric.InverseDeriv` | 5 + `Calculus.Catalog` | explicit import |
| `Topology.Order.LowerUpperTopology`, `Real.Sign`, `Gamma.Basic`, `DiophantineApproximation`, `UniqueFactorizationDomain.Finsupp`, `Real.OfDigits`, `Normed.Lp.lpSpace` | about 15 | explicit import of the one module each needs |
| `OSR.Export` (`LinearAlgebra.Complex.Orientation`) | 1 | explicit import |

The rename script (section 8) computes each new module's imports from the
constants it uses, so the import fix and the rename are one mechanical
step. **Stopgap list** (modules allowed `import Mathlib`): none expected. If
a module fails, it goes on a list in this document, with the reason.

## 8. Module layout and names

Today a module is named after the batch that produced it
(`IntegrationRec296`, `Lp62Cx32`, `Handoff/NextInvMisc315R1`), and one
section's theorems are spread over a median of 16 namespaces (up to 80 for
7.3.4). One namespace mixes a median of 2 sections (up to 52).

### Layout (the rule's file follows from its Rubi id)

```
OSR/Rubi/C<chapter>/S<section>/Stated.lean     generated: rule data and catalogue entries
OSR/Rubi/C<chapter>/S<section>/Proofs.lean     proofs and counterexamples, ℝ and ℂ, v1 and fractional
OSR/Rubi/C<chapter>/S<section>/Proofs<k>.lean  instead, for a section with more than 50 rules: rules 50(k-1)+1 … 50k
OSR/Rubi/C<chapter>/S<section>/Lemmas.lean     helper lemmas used by this section only
OSR/Rubi/C<chapter>/S<ancestor>/Lemmas.lean    helper lemmas shared by several sections: the lowest common section
OSR/Rubi/C<chapter>/S<section>/RuleLemmas.lean  lemmas about the statements of this section's own rules
OSR/Heads/<Name>.lean                          head meanings (section 6)
OSR/Toolkit/<Concept>.lean                     general toolkits, kept by concept (FractionalPower toolkits, SymDeriv, ComplexArctan, …)
```

For example, Rubi 1.1.1.2 #57 is in `OSR/Rubi/C1/S1_1_1_2/Proofs2.lean`
if the section has more than 50 rules, and in `Proofs.lean` otherwise. The
section sizes are fixed by the vendored rule lists, so the layout is
stable.

Rules per module, from the current export: today there are 761 proof
namespaces, with a median of 4 rules each (maximum 185). A section's rules
are spread over a median of 16.5 of them. After the rename: 171 sections
have rules (median 30 rules, maximum 244), which gives 242 proof modules
(46 sections split at 50 rules) and 171 `Stated` modules. **Each rule is in
exactly one proofs module.** A later proof of a rule may go to a new
`Proofs<k>` module of the section, so that old proofs are not checked again:
the rule's row then names the new module, which imports the old one. There are about 24,000 theorem declarations,
about 10,000 of them helpers. Each helper moves by where it is used: to its
section's `Lemmas`, or to the lowest common ancestor section's `Lemmas`.
Helpers keep their names unless two clash in the new namespace; then the
old module's short name is prefixed. Non-Rubi modules (Trigonometry,
Algebra, Logic, Calculus, the core) keep their names.

### Where a shared lemma goes

A change to a section should recheck that section and nothing else. Lake rebuilds every module
that imports a changed one, so what counts is what a module imports:

- A module of one section does not import the `Stated`, `Proofs`, or `RuleLemmas` module of
  another. What two sections need goes in a small file of `OSR/Toolkit`, named by its subject,
  that imports no `Stated` module. Look in the [list of shared lemmas](shared-lemmas.md) first.
- State a shared lemma for the expression or the general form, not for a rule: `f x ^ p`, not
  `rule5.body`. To reuse the proof of a rule, move the body of the proof into such a lemma, and
  keep the rule's theorem as a short application of it.
- A lemma that has to name a rule goes in the `RuleLemmas` file of the rule's section.
- Don't put the rules of other sections in a file's `attribute [local simp]` list. A rule that
  the file doesn't mention changes no proof, but its import makes the file depend on that section.
- Import the head of a special function, and its toolkit, only where they are used.

`just check-mine` counts the old theorems that a change makes Lake check again, and stops at a new
import between sections. A few links are kept on purpose, each in a module that few others import:
a rule of a list that reuses the proof of its twin, for example. Give the reason with
`--accept-link`. `python3 scripts/lemma_index.py` writes the list of shared lemmas from the comment
at the top of each file.

It also stops if a changed condition excludes parameters that the old one allowed, unless the
integrand or the result divides by zero there. `scripts/parameters_kept.py` tries small parameters,
often 0, that satisfy the old conditions; it finds losses, but does not prove that there are none.

### Names (derived from the Rubi id, stable)

| Kind | Convention | Example |
|---|---|---|
| section namespace | `OSR.Rubi.S<section, dots as _>` | `OSR.Rubi.S1_1_1_2` |
| rule (Rubi 4.17.3.0 release numbering) | `rule<n>` | `rule5` |
| rule (later rule list numbering, `data/rubi-rules.tsv`) | `listRule<n>` | `listRule169` |
| qualifier (variant) | `_<qualifier>` in lowerCamelCase, from the rule id's suffix, full words | `rule20_nondegenerate`, `listRule12_nondegenerateCorrected` |
| qualifier from a source sub-list (`misc`, `old`, `expo`, …) | spelled out in the reviewed qualifier table | `listRule21_miscellaneous` |
| proof, v1 statement | `<rule>_real` / `<rule>_complex` | `rule5_real` |
| proof, `fractional_powers/1` | `<rule>_fractional_real` / `_complex` | `rule5_fractional_real` |
| counterexample | `<rule>[_fractional]_counterexample_real` / `_complex` | `listRule23_counterexample_real` |
| v2 statement (open heads) | `<rule>_v2_real` / `_complex` (`HoldsX`); `_v2fractional_…` for `HoldsFX` | `listRule12_v2_complex` |

The rule ids in the exported JSON (`integration.rubi_1_1_1_2_r5`, …) are
the interchange identity used by engines and the status page. **I propose
keeping them unchanged.** The 349 hand-named ids (such as
`integration.sin_x_log_times_log_nondegenerate`) could be renamed to the
mechanical form at the same time, but that breaks outside consumers: a
decision for you.

Sample, 20 of 11,761 (old theorem → new theorem; the module follows the
layout):

| Old | New |
|---|---|
| `OSR.Rubi.Section1_1_1_2.r1112c5_holdsF_real` | `OSR.Rubi.S1_1_1_2.rule5_fractional_real` |
| `OSR.Rubi.Section1_1_1_3.r1113c1_holdsF_complex` | `OSR.Rubi.S1_1_1_3.rule1_fractional_complex` |
| `OSR.Rubi.Section7.atanhPowerParts_holdsF_real` | `OSR.Rubi.S7_3_1.rule1_fractional_real` |
| `OSR.Rubi.Section4_5_3.rubi4541r2Nondeg_holdsF_complex` | `OSR.Rubi.S4_5_4_1.listRule2_nondegenerate_fractional_complex` |
| `OSR.Rubi.Section7Stated.rubi731r169_holdsF_real` | `OSR.Rubi.S7_3_1.listRule169_fractional_real` |
| `OSR.IntegrationRec191.rubi4542r23_counterexample_real` | `OSR.Rubi.S4_5_4_2.listRule23_counterexample_real` |
| `OSR.Rubi.Section4_1_1.r4102c20Nondeg_holdsF_complex` | `OSR.Rubi.S4_1_0_2.rule20_nondegenerate_fractional_complex` |
| `OSR.Rubi.Section1StatedQuadratic.rubi1215r9_holdsF_real` | `OSR.Rubi.S1_2_1_5.listRule9_fractional_real` |
| `OSR.Rubi.Section2_3_6StatedCounterexamples.rubi23r15_counterexample_holdsF_real` | `OSR.Rubi.S2_3.listRule15_fractional_counterexample_real` |
| `OSR.Lp62Cx28.rubi4142r11_counterexample_complex` | `OSR.Rubi.S4_1_4_2.listRule11_counterexample_complex` |
| `OSR.IntegrationRec126.rubi734mr21_counterexample_real` | `OSR.Rubi.S7_3_4.listRule21_miscellaneous_counterexample_real` |
| `OSR.Lp37SourceCuts.rubi_4_3_10_r11_refuted_complex` | `OSR.Rubi.S4_3_10.listRule11_source_counterexample_complex` |
| `OSR.IntegrationRec125.rubi731r31_counterexample_real` | `OSR.Rubi.S7_3_1.listRule31_counterexample_real` |
| `OSR.Rubi.Section3.rubi33r1Nondeg_holdsF_real` | `OSR.Rubi.S3_3.listRule1_nondegenerate_fractional_real` |
| `OSR.Rubi.Section4StatedPowers.rubi4121r97_holdsF_real` | `OSR.Rubi.S4_1_2_1.listRule97_fractional_real` |
| `OSR.IntegrationRec29.rubi1236r3_counterexample_real` | `OSR.Rubi.S1_2_3_6.listRule3_counterexample_real` |
| `OSR.Rubi.Section1StatedCounterexamplesB.rubi1128r96_counterexample_holdsF_real` | `OSR.Rubi.S1_1_2_8.listRule96_fractional_counterexample_real` |
| `OSR.Lp53RefR7.r71_counterexample_real` | `OSR.Rubi.S6_7_9.rule33_counterexample_real` |
| `OSR.IntegrationRec246.rubi479r48Nondeg_complex` | `OSR.Rubi.S4_7_9.listRule48_nondegenerate_complex` |
| `OSR.IntegrationRec95.sinXLogNondeg_real` (`integration.sin_x_log_times_log_nondegenerate`) | `OSR.Rubi.S4_7_8.listRule45_nondegenerate_real` |

The rule declarations rename the same way (`r1112c5` → `OSR.Rubi.S1_1_1_2.rule5`).

### Tools (phase 2)

- `scripts/rename_v2/plan.py` writes `data/rename-v2.tsv` (old name, new
  name, old module, new module) for every declaration. It fails on any
  collision; a first dry run found 80 collisions, all from id qualifiers not
  yet in the table.
- `scripts/rename_v2/references.lean` elaborates each module and emits every
  resolved constant reference with its position, from the info trees.
  Renaming works on **resolved references**, not text, so short names under
  `open`/`namespace`, and the ``` ``name ``` and `` `name `` literals in
  catalogue entries, are all found.
- `scripts/rename_v2/apply.py` moves each declaration by its
  `DeclarationRanges`, rewrites references, computes each new module's
  imports from the constants it uses (this is also the import narrowing),
  and deletes the old files. **No aliases** are kept.
- `scripts/rename_v2/port_branch.py BRANCH` ports an open contributor
  branch, such as dtj2000's PRs. It takes the branch's diff against
  cd398a4, elaborates the changed files against the old names, applies the
  same map, puts each new theorem into its section's proofs module by its
  rule, and commits the result on top of core v2. Anything it cannot place
  (a new helper used across sections) it lists for a person to place.
- Generators and exporters use the new names and paths:
  `state_rubi_rules.py` (layout, `rule<n>`, the v2 constructs),
  `status_inventory.py`, `aggregate.py`, `export.py`/`Export.lean` (the
  `HoldsX` statements, the `@[osr_head]` registry), `check_file.py`,
  `verify_changed.py`, the site's theorem links, `CONTRIBUTING.md`,
  `AGENTS.md`, `docs/worked-example.md`.

## 9. Migration

- **Existing proved rules:** statements unchanged, proofs unchanged except
  for the mechanical rename and move (section 8) and the import fix
  (section 7).
- **Contributors:** a rule that uses no new construct is written as today.
  A newly statable rule is proved against `CRule.HoldsX hs r d`: `intro E hE`,
  then `osr_heads` (or `simp only [hX] at …` with the head equations), then
  the usual v1 proof. Open PRs, including dtj2000's, are ported by
  `port_branch.py`. We run it for them and push the result to a branch they
  can take; we post nothing without your go-ahead.
- `UPGRADE-NOTES.md` gets a "core v2" section; `CONTRIBUTING.md` gets the
  new names and layout.

## 10. Unlock counts and order

Counts are from a multi-blocker scan of the Rubi source of all 3,015
unsupported rules (`generated/*.report.json` records only the first
blocker). A rule counts as unlocked when none of its constructs remains
unsupported. These are upper estimates: the generator can still refuse a
rule for reasons the scan does not see, such as a condition on `x`.

| Item | Rules blocked only by this item | Rules touched | Cumulative, in this order |
|---|---|---|---|
| 1. syntactic predicates, witnesses, function metavariables | 897 | 1,404 | 897 |
| 2. polynomial schemas | 367 | 597 | 1,333 |
| 3. sharing and local constants | 212 | 404 | 1,709 |
| 4. imaginary unit (ℂ only) | 215 | 259 | 1,926 |
| 5. expansion helpers (identity reading) | 142 | 291 | 2,191 |
| 6. special-function heads (mechanism only; meanings later) | 520 | 591 | (2,776 once the heads have meanings) |
| still blocked | | | 239 (`SubstFor` 80, `FunctionOfQ` 78, `ReplaceAll` 47, `DerivativeDivides` 28, `Part` 22, …) |

Order of implementation: core constructs and statements (6), then 1, 2, 3,
5 and 4 in the generator, then the narrowed imports and the rename (7, 8)
as the last step before the single rebuild.

## 11. Prototype evidence

`CoreV2Proto/` builds with no `sorry`, `admit` or `native_decide`. It needs
only `lake env lean` per file.

- `Core.lean`: the v2 `Expr` (with hand-written `DecidableEq`), `Ext`,
  `Interp2`, mutual `eval`/`evalList`/`evalFns`/`Defined`, `Cond` with
  `pred`/`nrat`, `Meaning`, `HeadSem`, `Ext.Gives`/`Admits`, `Supported`,
  **`admits_nonempty` (non-vacuity, proved)**, and the statement
  `RuleV2.HoldsReal`.
- `Heads/Polynomial.lean`, `Heads/Gamma.lean`, `Heads/Denominator.lean`:
  head meanings in their own modules. The core never mentions them.
- `Examples.lean`:
  - Rubi 9.1 #12, `Int[a u] → a Int[u]` with `u` a function metavariable:
    **proved** for every function (`r91n12_holds`).
  - The false variant `Int[a u] → a² Int[u]`: **refuted**
    (`r91n12Wrong_refuted`). A function metavariable does not make a
    statement vacuous or trivially provable.
  - Rubi 1.1.1.5 #3, `Int[Px (a+bx)^m (c+dx)^n] → Int[PolynomialQuotient[Px,
    a+bx, x] (a+bx)^(m+1) (c+dx)^n]` with `PolyQ` and remainder zero:
    **proved for every polynomial `Px` of every degree** (`r11153_holds`),
    using `Polynomial.funext` and `EuclideanDomain.div_add_mod`.

## 12. Rebuild cost

Changing `Expr`/`Interp` invalidates every module (about 1,500 today,
about 600 after the restructure). From Lake's per-module times in local
logs (median 6 s, mean 12 s, `Integration.lean` 336 s), the full rebuild
is about 5–8 CPU-hours, or 2–3 hours of wall time at the machine's 3 Lean
slots. The narrowed import takes about 3 s and 1.7 GB off every module.
Contributors pay the same once; there is no published olean cache. After
v2, adding a head or a section rebuilds only its own modules.

**Measured (12-21).** The full v2 rebuild took 2,058 s wall time and 8,552 s
user time with 8 Lake jobs at one thread each. That is about 4.5 busy cores
out of 8 (4 performance cores and 4 efficiency cores).
`C1.S1_1_1_3.Proofs5` (850 s) ran alone for the last 200 s, so it and
`C6.S6_7_6.Proofs1` are split into five modules each (`SPLIT_UNITS` in
`scripts/rename_v2/plan.py`).

**Profiles in every build.** The library builds with Lean's profiler on
(`weakLeanArgs` in `lakefile.toml`). Its cost is not measurable. Every
build log therefore lists, per module, the cumulative time per category
(`simp`, `omega`, typeclass inference, and so on).

Per-declaration times need `-Dtrace.profiler=true` as well. That costs
26%, so it is added only for a profiling build.

`python3 scripts/build_profile.py LOG` lists the slowest modules,
declarations and categories.

## The real part of the polylogarithm

`osr1#re_polylog(n, z)` (a provisional name) is the real part of the principal polylogarithm `Li_n z`, for
real `z ≠ 1` and `n = 2, 3, 4`. For `z < 1` the polylogarithm is real, and this is RUBI's `PolyLog[n, z]`. For
`z > 1`, on the branch cut, `Li_n` is complex; its values just above and just below the cut are conjugates,
so their real part is the same. With `l = ln z`:

- `n = 2`: `π²/3 - l²/2 - Li_2(1/z)`
- `n = 3`: `Li_3(1/z) + π² l/3 - l³/6`
- `n = 4`: `-Li_4(1/z) + π⁴/45 + π² l²/6 - l⁴/24`

For example, in Mathematica it is `Re[PolyLog[2, 3]]`. `OSR/Toolkit/RePolyLogLimit.lean` proves that these
are the limits of `Re (Li_n w)` as a non-real `w` tends to `z`. The derivatives are `-ln|1 - z|/z` for `n = 2` and
`osr1#re_polylog(n - 1, z)/z` for `n = 3, 4`, on both sides of `1`. The point `z = 1` is left out, because
`Li_2` has no derivative there. No rule needs it: `z = 1` is a point where the integrand has no value.

Over ℝ RUBI's results for `(a + b arctanh(c x))^p/(d + e x)` and for `(a + b arctanh(c x))/(x √(d + e x²))`
have a value on a part of the domain only, because an argument of `PolyLog` passes `1`. Their `corrected`
variants use this function and hold on the whole domain.

## New names for approval

Core: `Expr.head`, `Expr.fn`, `Expr.bind`, `Cond.pred`, `Cond.nrat`,
`Interp.ext`, `Ext` (fields `head`, `headDefined`, `bind`, `bindDefined`,
`pred`, `fn`, `fnDefined`), `Ext.none`, `PFun` (`val`, `dom`), `Meaning`
(`point`, `binder`, `predicate`), `HeadSem` (`sym`, `real`, `complex`),
`Ext.Gives`, `Ext.Admits`, `Supported`, `admits_nonempty`,
`Interp.withExt`, `CRule.HoldsX`, `CRule.HoldsFX`, `Shape.antiderivShared`,
`AntiderivSharedHolds`, `CRule.witnesses`, attribute `@[osr_head]`, tactic
`osr_heads`, findings `syntactic:` and `expansion:`.

Head modules and symbols: `OSR/Heads/Polynomial` (`rubi1#PolyQ`,
`rubi1#PolynomialQuotient`, `rubi1#PolynomialRemainder`, `rubi1#Coeff`,
`rubi1#Expon`), `osr1#identity`, `osr1#constant` (compound `FreeQ`),
`OSR/Heads/Denominator` (`rubi1#Denominator`, `rubi1#Numerator`),
`OSR/Heads/ImaginaryUnit` (`nums1#i`), `OSR/Heads/Derivative`
(`calculus1#diff` as a binder), `OSR/Heads/Sum` (`arith1#sum`),
`OSR/Heads/GCD` (`arith1#gcd`), `OSR/Heads/Binomial` (`combinat1#binomial`),
`OSR/Heads/Comparison` (`osr1#agree`, `osr1#apart`, `osr1#above`,
`osr1#differentiable`, `osr1#piecewiseLinear`),
`OSR/Heads/Nonconstant` (`osr1#nonconstant`, provisional name),
`OSR/Heads/DomainConditions` (`osr1#defined_near`, `osr1#open_domain`),
`OSR/Heads/Gamma` (`hypergeo0#gamma`), `OSR/Heads/RePolyLog`
(`osr1#re_polylog`, provisional name). In exported conditions:
`osr1#off_cut_real_thin` (provisional name; `CRule.OffCutThinReal`, `<rule>_offCutThin_real`): points left
out over ℝ that contain no interval. The `rubi1` and `osr1` names are
new content dictionaries for Rubi's helpers and OSR's predicates; OpenMath
has no standard symbol for them.

Layout and names: `OSR/Rubi/C<n>/S<section>/{Stated,Proofs,Proofs<k>,Lemmas}.lean`,
`OSR/Heads/`, `OSR/Toolkit/`, namespace `OSR.Rubi.S<section>`, `rule<n>`,
`listRule<n>`, `_<qualifier>`, `_real`/`_complex`, `_fractional_`,
`_counterexample_`, `_v2_`, `_v2fractional_`, `_offCutThin_`, `_no_common_real_domain`, `data/rename-v2.tsv`,
`scripts/rename_v2/`.
