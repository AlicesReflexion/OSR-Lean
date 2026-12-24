# Good first proofs

Easy rules over ℝ in unclaimed units, each with a close proved rule to copy from. Claim the unit (the whole file) first; at most two picks per unit.

## [C7.S7_3_6.Proofs1](units/C7.S7_3_6.Proofs1.md)

### 7.3.6 #15 `rule15_exponent` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule15_exponent_real`, `rule15_exponent_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (a, n): fully proved only under fractional_powers/1.
- Closest proved rule: 7.3.6 #67, `OSR.Rubi.S7_3_6.rule67_fractional_real` in `OSR.Rubi.C7.S7_3_6.Proofs3` (similarity 0.92).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[E, Multiply[n., Atanh[Multiply[a., x_]]]], Power[Add[c_, Multiply[d., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]]}
result:     Multiply[Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[a, c, n], -1]]
```

## [C1.S1_2_1_2.Proofs1](units/C1.S1_2_1_2.Proofs1.md)

### 1.2.1.2 #8 `rule8` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule8_real`, `rule8_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.2 #4, `OSR.Rubi.S1_2_1_2.listRule4_fractional_real` in `OSR.Rubi.C1.S1_2_1_2.Proofs4` (similarity 1.0).
- Finding: nonzero: RUBI's pattern cannot match with d = 0 or e = 0 or b = 0 or c = 0 or p = 0, because Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the conditions d ≠ 0, e ≠ 0, b ≠ 0, c ≠ 0, p ≠ 0, which RUBI's rule leaves to its pattern.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Multiply[d, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Add[p, 1]], -1]]
```

## [C1.S1_1_3_2.Proofs10](units/C1.S1_1_3_2.Proofs10.md)

### 1.1.3.2 #2 `rule2` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule2_v2_real`, `rule2_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a `_v2fractional_` proof.
- Closest proved rule: 1.1.3.2 #3, `OSR.Rubi.S1_1_3_2.rule3_fractional_real` in `OSR.Rubi.C1.S1_1_3_2.Proofs1` (similarity 0.81).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, m, n}, x], EqQ[m, Add[n, Multiply[-1, 1]]]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Power[x, n]]], x]], Power[Multiply[b, n], -1]]
```

## [C1.S1_1_1_1.Proofs5](units/C1.S1_1_1_1.Proofs5.md)

### 1.1.1.1 #3 `listRule3` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule3_v2_real`, `listRule3_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a `_v2_` proof is complete.
- Closest proved rule: 1.1.1.1 #7, `OSR.Rubi.S1_1_1_1.rule7_v2fractional_real` in `OSR.Rubi.C1.S1_1_1_1.Proofs5` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., x_]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, x]], x]], Power[b, -1]]
```

## [C1.S1_1_2_2.Proofs5](units/C1.S1_1_2_2.Proofs5.md)

### 1.1.2.2 #1 `rule1` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule1_v2_real`, `rule1_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a `_v2_` proof is complete.
- Closest proved rule: 1.1.2.2 #2, `OSR.Rubi.S1_1_2_2.rule2_fractional_real` in `OSR.Rubi.C1.S1_1_2_2.Proofs1` (similarity 0.76).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Add[a_, Multiply[b., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Power[x, 2]]], x]], Power[Multiply[2, b], -1]]
```

## [C7.S7_3_4.Proofs10](units/C7.S7_3_4.Proofs10.md)

### 7.3.4 #19 `rule19` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule19_v2_real`, `rule19_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a `_v2_` proof is complete.
- Closest proved rule: 7.3.4 #21, `OSR.Rubi.S7_3_4.rule21_listRule35Section7_3_1_fractional_real` in `OSR.Rubi.C7.S7_3_4.Proofs1` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Add[a., Multiply[b., Atanh[Multiply[c., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], x]], Power[Multiply[b, c, d], -1]]
```

## [C7.S7_3_4.Proofs10](units/C7.S7_3_4.Proofs10.md)

### 7.3.4 #20 `rule20` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule20_v2_real`, `rule20_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a `_v2_` proof is complete.
- Closest proved rule: 7.3.4 #22, `OSR.Rubi.S7_3_4.rule22_listRule36Section7_3_1_fractional_real` in `OSR.Rubi.C7.S7_3_4.Proofs1` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Add[a., Multiply[b., Acoth[Multiply[c., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], x]], Power[Multiply[b, c, d], -1]]
```

## [C1.S1_1_1_1.Proofs5](units/C1.S1_1_1_1.Proofs5.md)

### 1.1.1.1 #22 `rule22` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule22_v2_real`, `rule22_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a `_v2_` proof is complete.
- Closest proved rule: 1.1.1.1 #7, `OSR.Rubi.S1_1_1_1.rule7_v2fractional_real` in `OSR.Rubi.C1.S1_1_1_1.Proofs5` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[c., Power[Add[a., Multiply[b., x_]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x]}
result:     Multiply[c, Log[RemoveContent[Add[a, Multiply[b, x]], x]], Power[b, -1]]
```

## [C1.S1_1_1_2.Proofs1](units/C1.S1_1_1_2.Proofs1.md)

### 1.1.1.2 #9 `rule9` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule9_real`, `rule9_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.2 #21, `OSR.Rubi.S1_1_1_2.listRule21_real` in `OSR.Rubi.C1.S1_1_1_2.Proofs3` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., x_]]], Sqrt[Add[c_, Multiply[d., x_]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], GtQ[a, 0], GtQ[Multiply[d, Power[b, -1]], 0]}
result:     Multiply[Acosh[Multiply[b, x, Power[a, -1]]], Power[Multiply[b, Sqrt[Multiply[d, Power[b, -1]]]], -1]]
```

## [C1.S1_1_2_1.Proofs1](units/C1.S1_1_2_1.Proofs1.md)

### 1.1.2.1 #12 `rule12` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule12_real`, `rule12_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.1 #6, `OSR.Rubi.S1_1_2_1.rule6_v2fractional_real` in `OSR.Rubi.C1.S1_1_2_1.Proofs4` (similarity 0.75).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], PosQ[Multiply[a, Power[b, -1]]]}
result:     Multiply[Rt[Multiply[a, Power[b, -1]], 2], Power[a, -1], Atan[Multiply[x, Power[Rt[Multiply[a, Power[b, -1]], 2], -1]]]]
```

## [C1.S1_2_1_1.Proofs1](units/C1.S1_2_1_1.Proofs1.md)

### 1.2.1.1 #2 `rule2` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule2_real`, `rule2_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.1 #3, `OSR.Rubi.S1_2_1_1.listRule3_fractional_real` in `OSR.Rubi.C1.S1_2_1_1.Proofs9` (similarity 0.88).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
conditions: {FreeQ[{a, b, c, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1]}
result:     Multiply[2, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[Multiply[2, p], 1], Add[b, Multiply[2, c, x]]], -1]]
```

## [C1.S1_2_2_2.Proofs1](units/C1.S1_2_2_2.Proofs1.md)

### 1.2.2.2 #2 `rule2` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule2_real`, `rule2_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.2.2 #4, `OSR.Rubi.S1_2_2_2.rule4_fractional_real` in `OSR.Rubi.C1.S1_2_2_2.Proofs1` (similarity 0.99).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m_], Power[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
conditions: {FreeQ[{b, c, d, m, p}, x], Not[IntegerQ[p]], EqQ[Add[m, Multiply[2, p], Multiply[-1, 1]], 0]}
result:     Multiply[Power[d, 3], Power[Multiply[d, x], Add[m, Multiply[-1, 3]]], Power[Add[Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[2, c, Add[p, 1]], -1]]
```

## [C1.S1_1_1_2.Proofs1](units/C1.S1_1_1_2.Proofs1.md)

### 1.1.1.2 #16 `rule16` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule16_real`, `rule16_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Closest proved rule: 1.1.1.2 #4, `OSR.Rubi.S1_1_1_2.listRule4_fractional_real` in `OSR.Rubi.C1.S1_1_1_2.Proofs2` (similarity 0.93).
- Finding: nonzero: RUBI's pattern cannot match with b = 0 or m = 0 or d = 0 or n = 0, because Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the conditions b ≠ 0, m ≠ 0, d ≠ 0, n ≠ 0, which RUBI's rule leaves to its pattern.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, m, n}, x], EqQ[Add[m, n, 2], 0], NeQ[m, -1]}
result:     Multiply[Power[Add[a, Multiply[b, x]], Add[m, 1]], Power[Add[c, Multiply[d, x]], Add[n, 1]], Power[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Add[m, 1]], -1]]
```

## [C4.S4_3_2_1.Proofs6](units/C4.S4_3_2_1.Proofs6.md)

### 4.3.2.1 #9 `rule9` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule9_v2_real`, `rule9_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a `_v2_` proof is complete.
- Closest proved rule: 4.3.2.1 #3, `OSR.Rubi.S4_3_2_1.rule3_real` in `OSR.Rubi.C4.S4_3_2_1.Proofs1` (similarity 0.79).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[c_, Multiply[d., tan[Add[e., Multiply[f., x_]]]]], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Power[b, 2]], 0], EqQ[Add[Multiply[a, c], Multiply[b, d]], 0]}
result:     Multiply[c, Power[Multiply[b, f], -1], Log[RemoveContent[Add[Multiply[a, Cos[Add[e, Multiply[f, x]]]], Multiply[b, Sin[Add[e, Multiply[f, x]]]]], x]]]
```

## [C7.S7_3_6.Proofs1](units/C7.S7_3_6.Proofs1.md)

### 7.3.6 #13 `rule13_exponent` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule13_exponent_real`, `rule13_exponent_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (a, n): fully proved only under fractional_powers/1.
- Closest proved rule: 7.3.6 #68, `OSR.Rubi.S7_3_6.rule68_fractional_real` in `OSR.Rubi.C7.S7_3_6.Proofs3` (similarity 0.95).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[n]]}
result:     Multiply[Add[n, Multiply[-1, a, x]], Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], Multiply[-1, 1]], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

## [C1.S1_2_1_2.Proofs1](units/C1.S1_2_1_2.Proofs1.md)

### 1.2.1.2 #26 `rule26` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule26_real`, `rule26_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.2 #22, `OSR.Rubi.S1_2_1_2.listRule22_fractional_real` in `OSR.Rubi.C1.S1_2_1_2.Proofs5` (similarity 0.92).
- Finding: nonzero: RUBI's pattern cannot match with e = 0 or m = 0 or b = 0 or c = 0 or p = 0, because Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the conditions e ≠ 0, m ≠ 0, b ≠ 0, c ≠ 0, p ≠ 0, which RUBI's rule leaves to its pattern.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], EqQ[Add[m, p], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]]
```

## [C4.S4_5_3_1.Proofs1](units/C4.S4_5_3_1.Proofs1.md)

### 4.5.3.1 #16 `rule16` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule16_real`, `rule16_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Closest proved rule: 4.5.3.1 #4, `OSR.Rubi.S4_5_3_1.rule4_nondegenerate_fractional_real` in `OSR.Rubi.C4.S4_5_3_1.Proofs1` (similarity 0.92).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], n_], Add[A_, Multiply[B., csc[Add[e., Multiply[f., x_]]]]]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f, A, B, m, n}, x], NeQ[Add[Multiply[A, b], Multiply[-1, a, B]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[m, n, 1], 0], EqQ[Add[Multiply[a, A, m], Multiply[-1, b, B, n]], 0]}
result:     Multiply[A, Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], n], Power[Multiply[f, n], -1]]
```

## [C4.S4_7_9.Proofs4](units/C4.S4_7_9.Proofs4.md)

### 4.7.9 #83 `rule83` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule83_real`, `rule83_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.7.9 #82, `OSR.Rubi.S4_7_9.rule82_real` in `OSR.Rubi.C4.S4_7_9.Proofs4` (similarity 0.93).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[Power[Cos[Multiply[a., x_]], 2], Power[Power[Add[Multiply[c., Cos[Multiply[a., x_]]], Multiply[d., x_, Sin[Multiply[a., x_]]]], 2], -1]], x_symbol]
conditions: {FreeQ[{a, c, d}, x], EqQ[Add[Multiply[a, c], Multiply[-1, d]], 0]}
result:     Add[Multiply[1, Power[Multiply[Power[d, 2], x], -1]], Multiply[-1, Cos[Multiply[a, x]], Power[Multiply[a, d, x, Add[Multiply[d, x, Sin[Multiply[a, x]]], Multiply[c, Cos[Multiply[a, x]]]]], -1]]]
```

## [C4.S4_7_4.Proofs1](units/C4.S4_7_4.Proofs1.md)

### 4.7.4 #8 `rule8` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule8_real`, `rule8_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Closest proved rule: 4.7.4 #10, `OSR.Rubi.S4_7_4.rule10_fractional_real` in `OSR.Rubi.C4.S4_7_4.Proofs1` (similarity 0.96).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m_], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, g, m, p}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]], EqQ[Add[m, p, Multiply[-1, 1]], 0]}
result:     Multiply[Power[e, 2], Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, Multiply[-1, 2]]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], Add[p, 1]], Power[Multiply[2, b, g, Add[p, 1]], -1]]
```

## [C4.S4_7_4.Proofs1](units/C4.S4_7_4.Proofs1.md)

### 4.7.4 #9 `rule9` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule9_real`, `rule9_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Closest proved rule: 4.7.4 #11, `OSR.Rubi.S4_7_4.rule11_fractional_real` in `OSR.Rubi.C4.S4_7_4.Proofs1` (similarity 0.96).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., sin[Add[a., Multiply[b., x_]]]], m_], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, g, m, p}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]], EqQ[Add[m, p, Multiply[-1, 1]], 0]}
result:     Multiply[-1, Power[e, 2], Power[Multiply[e, Sin[Add[a, Multiply[b, x]]]], Add[m, Multiply[-1, 2]]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], Add[p, 1]], Power[Multiply[2, b, g, Add[p, 1]], -1]]
```

## [C1.S1_2_1_2.Proofs2](units/C1.S1_2_1_2.Proofs2.md)

### 1.2.1.2 #27 `rule27` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule27_real`, `rule27_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.2 #2, `OSR.Rubi.S1_2_1_2.rule2_nondegenerate_fractional_real` in `OSR.Rubi.C1.S1_2_1_2.Proofs1` (similarity 0.92).
- Finding: nonzero: RUBI's pattern cannot match with e = 0 or m = 0 or b = 0 or c = 0 or p = 0, because Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the conditions e ≠ 0, m ≠ 0, b ≠ 0, c ≠ 0, p ≠ 0, which RUBI's rule leaves to its pattern.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], EqQ[Add[m, Multiply[2, p], 2], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], -1]]
```

## [C4.S4_3_12.Proofs](units/C4.S4_3_12.Proofs.md)

### 4.3.12 #4 `rule4` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule4_real`, `rule4_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.13 #12, `OSR.Rubi.S4_1_13.rule12_real` in `OSR.Rubi.C4.S4_1_13.Proofs1` (similarity 0.88).
- Finding: conditions: RUBI's EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Cot[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Multiply[e, Log[Sin[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], Power[Multiply[2, c], -1]]
```

## [C7.S7_1_3.Proofs](units/C7.S7_1_3.Proofs.md)

### 7.1.3 #2 `rule2` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule2_real`, `rule2_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 7.1.3 #3, `OSR.Rubi.S7_1_3.rule3_fractional_real` in `OSR.Rubi.C7.S7_1_3.Proofs` (similarity 0.89).
- Finding: conditions: RUBI's EqQ[e, Multiply[Power[c, 2], d]] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], Add[a., Multiply[b., Asinh[Multiply[c., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]]}
result:     Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]], Log[Add[a, Multiply[b, Asinh[Multiply[c, x]]]]]]
```

## [C4.S4_3_12.Proofs](units/C4.S4_3_12.Proofs.md)

### 4.3.12 #3 `rule3` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule3_real`, `rule3_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.13 #11, `OSR.Rubi.S4_1_13.rule11_real` in `OSR.Rubi.C4.S4_1_13.Proofs1` (similarity 0.88).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Tan[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Multiply[-1, e, Log[Cos[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], Power[Multiply[2, c], -1]]
```

## [C1.S1_2_1_2.Proofs13](units/C1.S1_2_1_2.Proofs13.md)

### 1.2.1.2 #7 `rule7` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule7_v2_real`, `rule7_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a `_v2_` proof is complete.
- Closest proved rule: 1.1.1.2 #2, `OSR.Rubi.S1_1_1_2.listRule2_real` in `OSR.Rubi.C1.S1_1_1_2.Proofs2` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Multiply[d, Log[RemoveContent[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], x]], Power[b, -1]]
```

## [C4.S4_3_1_1.Proofs2](units/C4.S4_3_1_1.Proofs2.md)

### 4.3.1.1 #3 `rule3` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule3_v2_real`, `rule3_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a `_v2_` proof is complete.
- Closest proved rule: 4.1.1.1 #6, `OSR.Rubi.S4_1_1_1.rule6_real` in `OSR.Rubi.C4.S4_1_1_1.Proofs1` (similarity 0.73).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[tan[Add[c., Multiply[d., x_]]], x_symbol]
conditions: {FreeQ[{c, d}, x]}
result:     Multiply[-1, Log[RemoveContent[Cos[Add[c, Multiply[d, x]]], x]], Power[d, -1]]
```

## [C7.S7_2_3.Proofs](units/C7.S7_2_3.Proofs.md)

### 7.2.3 #3 `rule3` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule3_real`, `rule3_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 7.2.3 #5, `OSR.Rubi.S7_2_3.rule5_fractional_real` in `OSR.Rubi.C7.S7_2_3.Proofs` (similarity 0.89).
- Finding: complex: not proved; the proof was written before transc1#arccosh had a complex interpretation.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]], Log[Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

## [C1.S1_1_2_1.Proofs1](units/C1.S1_1_2_1.Proofs1.md)

### 1.1.2.1 #11 `rule11` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule11_real`, `rule11_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.1 #6, `OSR.Rubi.S1_1_2_1.rule6_v2fractional_real` in `OSR.Rubi.C1.S1_1_2_1.Proofs4` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], PosQ[Multiply[a, Power[b, -1]]], Or[LtQ[a, 0], LtQ[b, 0]]}
result:     Multiply[-1, Power[Multiply[Rt[Multiply[-1, a], 2], Rt[Multiply[-1, b], 2]], -1], Atan[Multiply[Rt[Multiply[-1, b], 2], x, Power[Rt[Multiply[-1, a], 2], -1]]]]
```

## [C4.S4_5_3_1.Proofs1](units/C4.S4_5_3_1.Proofs1.md)

### 4.5.3.1 #19 `rule19` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule19_real`, `rule19_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only under fractional_powers/1.
- Closest proved rule: 4.5.3.1 #4, `OSR.Rubi.S4_5_3_1.rule4_nondegenerate_fractional_real` in `OSR.Rubi.C4.S4_5_3_1.Proofs1` (similarity 0.89).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], n_], Add[A_, Multiply[B., csc[Add[e., Multiply[f., x_]]]]]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f, A, B, n}, x], NeQ[Add[Multiply[A, b], Multiply[-1, a, B]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Multiply[A, b, Add[Multiply[2, n], 1]], Multiply[2, a, B, n]], 0]}
result:     Multiply[-2, b, B, Cot[Add[e, Multiply[f, x]]], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], n], Power[Multiply[f, Add[Multiply[2, n], 1], Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]]], -1]]
```

## [C4.S4_7_4.Proofs2](units/C4.S4_7_4.Proofs2.md)

### 4.7.4 #53 `rule53` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule53_real`, `rule53_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Closest proved rule: 4.7.4 #10, `OSR.Rubi.S4_7_4.rule10_fractional_real` in `OSR.Rubi.C4.S4_7_4.Proofs1` (similarity 0.77).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m.], sin[Add[c., Multiply[d., x_]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], Abs[Add[m, 2]]]}
result:     Multiply[-1, Add[m, 2], Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, 1]], Cos[Multiply[Add[m, 1], Add[a, Multiply[b, x]]]], Power[Multiply[d, e, Add[m, 1]], -1]]
```

## [C1.S1_2_1_4List.Proofs2](units/C1.S1_2_1_4List.Proofs2.md)

### 1.2.1.4 #33 `listRule33` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule33_real`, `listRule33_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.4 #15, `OSR.Rubi.S1_2_1_4List.listRule15_fractional_real` in `OSR.Rubi.C1.S1_2_1_4List.Proofs1` (similarity 0.95).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, g, m, n, p}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p, Multiply[-1, 1]], 0], EqQ[Add[Multiply[e, f, Add[p, 1]], Multiply[-1, d, g, Add[Multiply[2, n], p, 3]]], 0], NeQ[Add[n, p, 2], 0]}
result:     Multiply[Power[e, 2], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, g, Add[n, p, 2]], -1]]
```

## [C4.S4_5_2_2.Proofs1](units/C4.S4_5_2_2.Proofs1.md)

### 4.5.2.2 #4 `rule4` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule4_real`, `rule4_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Closest proved rule: 4.5.2.2 #1, `OSR.Rubi.S4_5_2_2.rule1_fractional_real` in `OSR.Rubi.C4.S4_5_2_2.Proofs1` (similarity 0.91).
- Finding: complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals; no complex proof is given yet.

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m.], Sqrt[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[m, Multiply[-1, Power[2, -1]]]}
result:     Multiply[2, a, c, Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[b, f, Add[Multiply[2, m], 1], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]]], -1]]
```

## [C4.S4_7_4.Proofs2](units/C4.S4_7_4.Proofs2.md)

### 4.7.4 #34 `rule34` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule34_real`, `rule34_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 4.7.4 #36, `OSR.Rubi.S4_7_4.rule36_fractional_real` in `OSR.Rubi.C4.S4_7_4.Proofs2` (similarity 0.98).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m.], Power[Multiply[f., sin[Add[a., Multiply[b., x_]]]], n.], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]], EqQ[Add[m, p, 1], 0]}
result:     Multiply[e, Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, Multiply[-1, 1]]], Power[Multiply[f, Sin[Add[a, Multiply[b, x]]]], Add[n, 1]], Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], p], Power[Multiply[b, f, Add[n, p, 1]], -1]]
```

## [C1.S1_1_2_9.Proofs2](units/C1.S1_1_2_9.Proofs2.md)

### 1.1.2.9 #31 `rule31` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule31_real`, `rule31_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.3 #25, `OSR.Rubi.S1_2_1_3List.listRule25_nondegenerate_fractional_real` in `OSR.Rubi.C1.S1_2_1_3List.Proofs1` (similarity 0.95).
- Finding: nonzero: RUBI's pattern cannot match with d = 0 or e = 0 or m = 0 or g = 0 or a = 0 or c = 0 or p = 0, because Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the conditions d ≠ 0, e ≠ 0, m ≠ 0, g ≠ 0, a ≠ 0, c ≠ 0, p ≠ 0, which RUBI's rule leave…

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, g, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, e, f, Add[m, Multiply[2, p], 2]], Multiply[c, d, g, m]], 0]}
result:     Multiply[g, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[m, Multiply[2, p], 2]], -1]]
```

## [C1.S1_2_1_4List.Proofs1](units/C1.S1_2_1_4List.Proofs1.md)

### 1.2.1.4 #14 `listRule14` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule14_real`, `listRule14_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.4 #15, `OSR.Rubi.S1_2_1_4List.listRule15_fractional_real` in `OSR.Rubi.C1.S1_2_1_4List.Proofs1` (similarity 0.93).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0], EqQ[Add[Multiply[c, e, f], Multiply[c, d, g], Multiply[-1, b, e, g]], 0], NeQ[Add[m, Multiply[-1, n], Multiply[-1, 1]], 0]}
result:     Multiply[-1, e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[m, Multiply[-1, n], Multiply[-1, 1]]], -1]]
```

## [C1.S1_2_2_3.Proofs1](units/C1.S1_2_2_3.Proofs1.md)

### 1.2.2.3 #2 `rule2` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule2_real`, `rule2_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.1.2.4 #22, `OSR.Rubi.S1_1_2_4.rule22_fractional_real` in `OSR.Rubi.C1.S1_1_2_4.Proofs1` (similarity 0.88).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
conditions: {FreeQ[{b, c, d, e, p}, x], Not[IntegerQ[p]], NeQ[Add[Multiply[4, p], 3], 0], EqQ[Add[Multiply[b, e, Add[Multiply[2, p], 1]], Multiply[-1, c, d, Add[Multiply[4, p], 3]]], 0]}
result:     Multiply[e, Power[Add[Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[c, Add[Multiply[4, p], 3], x], -1]]
```

## [C7.S7_2_3.Proofs](units/C7.S7_2_3.Proofs.md)

### 7.2.3 #4 `rule4_source` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule4_source_real`, `rule4_source_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 7.2.3 #6, `OSR.Rubi.S7_2_3.rule6_fractional_real` in `OSR.Rubi.C7.S7_2_3.Proofs` (similarity 0.93).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]], Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]]}
result:     Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Power[Sqrt[Add[d1, Multiply[e1, x]]], -1]]], Simp[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d2, Multiply[e2, x]]], -1]]], Log[Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

## [C4.S4_1_3_1.Proofs1](units/C4.S4_1_3_1.Proofs1.md)

### 4.1.3.1 #14 `rule14` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule14_real`, `rule14_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only under fractional_powers/1.
- Closest proved rule: 4.1.3.1 #9, `OSR.Rubi.S4_1_3_1.rule9_nondegenerate_fractional_real` in `OSR.Rubi.C4.S4_1_3_1.Proofs1` (similarity 0.87).
- Finding: conditions: RUBI's NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]; EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]; NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]; EqQ[Add[Multiply[A, b, d, Add[Multiply[2, n], 3]], Multiply[-1, B, Add[Multiply[b, c], Multiply[-1, 2, …

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Power[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, A, B, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], EqQ[Add[Multiply[A, b, d, Add[Multiply[2, n], 3]], Multiply[-1, B, Add[Multiply[b, c], Multiply[-1, 2, a, d, Add[n, 1]]]]], 0]}
result:     Multiply[-2, b, B, Cos[Add[e, Multiply[f, x]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Power[Multiply[d, f, Add[Multiply[2, n], 3], Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]]], -1]]
```

## [C1.S1_1_3_8.Proofs1](units/C1.S1_1_3_8.Proofs1.md)

### 1.1.3.8 #1 `rule1` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule1_real`, `rule1_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, q, r): fully proved only under fractional_powers/1.
- Closest proved rule: 1.1.3.8 #2, `OSR.Rubi.S1_1_3_8.rule2_fractional_real` in `OSR.Rubi.C1.S1_1_3_8.Proofs7` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Add[e_, Multiply[f., Power[x_, q.]], Multiply[g., Power[x_, r.]], Multiply[h., Power[x_, n.]]], Power[Power[Add[a_, Multiply[c., Power[x_, n.]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, e, f, g, h, m, n}, x], EqQ[q, Multiply[n, Power[4, -1]]], EqQ[r, Multiply[3, n, Power[4, -1]]], EqQ[Add[Multiply[4, m], Multiply[-1, n], 4], 0], EqQ[Add[Multiply[c, e], Multiply[a, h]], 0]}
result:     Multiply[-1, Add[Multiply[2, a, g], Multiply[4, a, h, Power[x, Multiply[n, Power[4, -1]]]], Multiply[-1, 2, c, f, Power[x, Multiply[n, Power[2, -1]]]]], Power[Multiply[a, c, n, Sqrt[Add[a, Multiply[c, Power[x, n]]]]], -1]]
```

## [C1.S1_1_2_7.Proofs1](units/C1.S1_1_2_7.Proofs1.md)

### 1.1.2.7 #8 `rule8` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule8_real`, `rule8_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.2 #22, `OSR.Rubi.S1_2_1_2.listRule22_fractional_real` in `OSR.Rubi.C1.S1_2_1_2.Proofs5` (similarity 0.94).
- Finding: nonzero: RUBI's pattern cannot match with c = 0 or d = 0 or n = 0 or a = 0 or b = 0 or p = 0, because Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the conditions c ≠ 0, d ≠ 0, n ≠ 0, a ≠ 0, b ≠ 0, p ≠ 0, which RUBI's rule leaves to its pattern.

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], n_], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, n, p}, x], EqQ[Add[Multiply[b, Power[c, 2]], Multiply[a, Power[d, 2]]], 0], EqQ[Add[n, p], 0]}
result:     Multiply[d, Power[Add[c, Multiply[d, x]], Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Add[p, 1]], -1]]
```

## [C1.S1_2_1_1.Proofs5](units/C1.S1_2_1_1.Proofs5.md)

### 1.2.1.1 #8 `listRule8` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule8_v2_real`, `listRule8_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a `_v2_` proof is complete.
- Closest proved rule: 1.1.2.1 #2, `OSR.Rubi.S1_1_2_1.rule2_nondegenerate_fractional_real` in `OSR.Rubi.C1.S1_1_2_1.Proofs6` (similarity 0.7).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{b, c}, x]}
result:     Add[Multiply[Log[x], Power[b, -1]], Multiply[-1, Log[RemoveContent[Add[b, Multiply[c, x]], x]], Power[b, -1]]]
```

## [C1.S1_2_1_4List.Proofs1](units/C1.S1_2_1_4List.Proofs1.md)

### 1.2.1.4 #17 `listRule17` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule17_real`, `listRule17_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.4 #15, `OSR.Rubi.S1_2_1_4List.listRule15_fractional_real` in `OSR.Rubi.C1.S1_2_1_4List.Proofs1` (similarity 0.93).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, g, m, n, p}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0], EqQ[Add[m, Multiply[-1, n], Multiply[-1, 2]], 0]}
result:     Multiply[-1, Power[e, 2], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[n, 1], Add[Multiply[e, f], Multiply[d, g]]], -1]]
```

## [C1.S1_2_1_4List.Proofs2](units/C1.S1_2_1_4List.Proofs2.md)

### 1.2.1.4 #32 `listRule32` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule32_real`, `listRule32_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.4 #15, `OSR.Rubi.S1_2_1_4List.listRule15_fractional_real` in `OSR.Rubi.C1.S1_2_1_4List.Proofs1` (similarity 0.86).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p, Multiply[-1, 1]], 0], EqQ[Add[Multiply[b, e, g, Add[n, 1]], Multiply[c, e, f, Add[p, 1]], Multiply[-1, c, d, g, Add[Multiply[2, n], p, 3]]], 0], NeQ[Add[n, p, 2], 0]}
result:     Multiply[Power[e, 2], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, g, Add[n, p, 2]], -1]]
```

## [C4.S4_1_6.Proofs1](units/C4.S4_1_6.Proofs1.md)

### 4.1.6 #26 `rule26` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule26_real`, `rule26_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.6 #32, `OSR.Rubi.S4_1_6.rule32_fractional_real` in `OSR.Rubi.C4.S4_1_6.Proofs2` (similarity 0.85).
- Finding: conditions: RUBI's NeQ[Add[Power[b, 2], Power[c, 2]], 0]; EqQ[Add[Multiply[A, Add[Power[b, 2], Power[c, 2]]], Multiply[-1, a, b, B]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.

```
pattern:    Int[Multiply[Add[A., Multiply[B., cos[Add[d., Multiply[e., x_]]]]], Power[Add[a., Multiply[b., cos[Add[d., Multiply[e., x_]]]], Multiply[c., sin[Add[d., Multiply[e., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, A, B}, x], NeQ[Add[Power[b, 2], Power[c, 2]], 0], EqQ[Add[Multiply[A, Add[Power[b, 2], Power[c, 2]]], Multiply[-1, a, b, B]], 0]}
result:     Add[Multiply[b, B, x, Power[Add[Power[b, 2], Power[c, 2]], -1]], Multiply[c, B, Log[Add[a, Multiply[b, Cos[Add[d, Multiply[e, x]]]], Multiply[c, Sin[Add[d, Multiply[e, x]]]]]], Power[Multiply[e, Add[Power[b, 2], Power[c, 2]]], -1]]]
```

## [C1.S1_1_2_9.Proofs3](units/C1.S1_1_2_9.Proofs3.md)

### 1.1.2.9 #64 `rule64` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule64_real`, `rule64_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.1.2.9 #40, `OSR.Rubi.S1_1_2_9.rule40_nondegenerate_fractional_real` in `OSR.Rubi.C1.S1_1_2_9.Proofs2` (similarity 0.89).
- Finding: nonzero: RUBI's pattern cannot match with d = 0 or e = 0 or m = 0 or g = 0 or n = 0 or a = 0 or c = 0 or p = 0, because Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the conditions d ≠ 0, e ≠ 0, m ≠ 0, g ≠ 0, n ≠ 0, a ≠ 0, c ≠ 0, p ≠ 0, which R…

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, g, m, n, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[m, p], 0], EqQ[Add[m, Multiply[-1, n], Multiply[-1, 2]], 0]}
result:     Multiply[-1, Power[e, 2], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[n, 1], Add[Multiply[e, f], Multiply[d, g]]], -1]]
```

## [C4.S4_1_6.Proofs1](units/C4.S4_1_6.Proofs1.md)

### 4.1.6 #25 `rule25` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule25_real`, `rule25_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.6 #31, `OSR.Rubi.S4_1_6.rule31_fractional_real` in `OSR.Rubi.C4.S4_1_6.Proofs2` (similarity 0.85).
- Finding: conditions: RUBI's NeQ[Add[Power[b, 2], Power[c, 2]], 0]; EqQ[Add[Multiply[A, Add[Power[b, 2], Power[c, 2]]], Multiply[-1, a, c, C]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.

```
pattern:    Int[Multiply[Add[A., Multiply[C., sin[Add[d., Multiply[e., x_]]]]], Power[Add[a., Multiply[b., cos[Add[d., Multiply[e., x_]]]], Multiply[c., sin[Add[d., Multiply[e., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, A, C}, x], NeQ[Add[Power[b, 2], Power[c, 2]], 0], EqQ[Add[Multiply[A, Add[Power[b, 2], Power[c, 2]]], Multiply[-1, a, c, C]], 0]}
result:     Add[Multiply[c, C, x, Power[Add[Power[b, 2], Power[c, 2]], -1]], Multiply[-1, b, C, Log[Add[a, Multiply[b, Cos[Add[d, Multiply[e, x]]]], Multiply[c, Sin[Add[d, Multiply[e, x]]]]]], Power[Multiply[e, Add[Power[b, 2], Power[c, 2]]], -1]]]
```

## [C4.S4_5_2_2.Proofs1](units/C4.S4_5_2_2.Proofs1.md)

### 4.5.2.2 #3 `rule3_source` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule3_source_real`, `rule3_source_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.5.2.2 #1, `OSR.Rubi.S4_5_2_2.rule1_fractional_real` in `OSR.Rubi.C4.S4_5_2_2.Proofs1` (similarity 0.81).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Sqrt[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]], Power[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Multiply[a, c, Log[Add[1, Multiply[b, Power[a, -1], Csc[Add[e, Multiply[f, x]]]]]], Cot[Add[e, Multiply[f, x]]], Power[Multiply[b, f, Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]]], -1]]
```

## [C1.S1_4_3.Proofs2](units/C1.S1_4_3.Proofs2.md)

### 1.4.3 #29 `rule29` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule29_real`, `rule29_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.4.3 #48, `OSR.Rubi.S1_4_3.rule48_fractional_real` in `OSR.Rubi.C1.S1_4_3.Proofs2` (similarity 0.82).
- Finding: complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals; no complex proof is given yet.

```
pattern:    Int[Sqrt[Add[a_, Multiply[b., Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2], c]], 0]}
result:     Add[Multiply[2, Power[b, 2], d, Power[x, 3], Power[Multiply[3, Power[Add[a, Multiply[b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]], Multiply[3, Power[2, -1]]]], -1]], Multiply[2, a, x, Power[Sqrt[Add[a, Multiply[b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]], -1]]]
```

## [C7.S7_3_6.Proofs4](units/C7.S7_3_6.Proofs4.md)

### 7.3.6 #82 `rule82` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rule82_v2_real`, `rule82_v2fractional_real` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (a, b, c, n): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 7.3.6 #82, `OSR.Rubi.S7_3_6.rule82_v2fractional_complex` in `OSR.Rubi.C7.S7_3_6.Proofs4` (similarity 1.0).
- Finding: branch cut over C: stated where 1 + c (a + b x) is not 0 or a negative real number and 1 + (-1) (c (a + b x)) is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[u., Power[E, Multiply[n_, Acoth[Multiply[c., Add[a_, Multiply[b., x_]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], IntegerQ[Multiply[n, Power[2, -1]]]}
result:     Star[Power[-1, Multiply[n, Power[2, -1]]], Int[Multiply[u, Power[E, Multiply[n, Atanh[Multiply[c, Add[a, Multiply[b, x]]]]]]], x]]
```

## [C1.S1_1_1_1.ProofsLocallyConstantFactor](units/C1.S1_1_1_1.ProofsLocallyConstantFactor.md)

### 1.1.1.1 #29 `rule29` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rule29_v2_real`, `rule29_v2fractional_real` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.1 #29, `OSR.Rubi.S1_1_1_1.rule29_v2fractional_complex` in `OSR.Rubi.C1.S1_1_1_1.ProofsLocallyConstantFactor` (similarity 1.0).
- Finding: branch cut over C: stated where x is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Multiply[a., Power[x_, n.]], p_]], x_symbol]
conditions: {FreeQ[{a, m, n, p}, x]}
result:     Star[Multiply[Power[Multiply[a, Power[x, n]], p], Power[Power[x, Multiply[n, p]], -1]], Int[Power[x, Add[m, Multiply[n, p]]], x]]
```

## [C1.S1_1_4_1.Proofs](units/C1.S1_1_4_1.Proofs.md)

### 1.1.4.1 #1 `rule1` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule1_real`, `rule1_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (j, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.2.2 #4, `OSR.Rubi.S1_2_2_2.rule4_fractional_real` in `OSR.Rubi.C1.S1_2_2_2.Proofs1` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n.]]], p_], x_symbol]
conditions: {FreeQ[{a, b, j, n, p}, x], Not[IntegerQ[p]], NeQ[n, j], EqQ[Add[Multiply[j, p], Multiply[-1, n], j, 1], 0]}
result:     Multiply[Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, Add[n, Multiply[-1, j]], Add[p, 1], Power[x, Add[n, Multiply[-1, 1]]]], -1]]
```

## [C4.S4_1_1_1.Proofs1](units/C4.S4_1_1_1.Proofs1.md)

### 4.1.1.1 #27 `rule27` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule27_real`, `rule27_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.1.1 #18, `OSR.Rubi.S4_1_1_1.rule18_real` in `OSR.Rubi.C4.S4_1_1_1.Proofs1` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., sin[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], GtQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], PosQ[a]}
result:     With[{Set[q, Rt[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 2]]}, Add[Multiply[x, Power[q, -1]], Multiply[2, Power[Multiply[d, q], -1], Atan[Multiply[b, Cos[Add[c, Multiply[d, x]]], Power[Add[a, q, Multiply[b, Sin[Add[c, Multiply[d, x]]]]], -1]]]]]]
```

## [C1.S1_2_3_3.Proofs1](units/C1.S1_2_3_3.Proofs1.md)

### 1.2.3.3 #8 `rule8` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule8_real`, `rule8_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, n2, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.4 #15, `OSR.Rubi.S1_2_1_4List.listRule15_fractional_real` in `OSR.Rubi.C1.S1_2_1_4List.Proofs1` (similarity 0.88).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, n_]]], Power[Add[Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
conditions: {FreeQ[{b, c, d, e, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[p]], NeQ[Add[Multiply[n, Add[Multiply[2, p], 1]], 1], 0], EqQ[Add[Multiply[b, e, Add[Multiply[n, p], 1]], Multiply[-1, c, d, Add[Multiply[n, Add[Multiply[2, p], 1]], 1]]], 0]}
result:     Multiply[e, Power[x, Add[Multiply[-1, n], 1]], Power[Add[Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[c, Add[Multiply[n, Add[Multiply[2, p], 1]], 1]], -1]]
```

## [C1.S1_1_3_1.ProofsLocallyConstantFactor](units/C1.S1_1_3_1.ProofsLocallyConstantFactor.md)

### 1.1.3.1 #1 `listRule1` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `listRule1_v2_real`, `listRule1_v2fractional_real` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.1 #1, `OSR.Rubi.S1_1_3_1.listRule1_v2fractional_complex` in `OSR.Rubi.C1.S1_1_3_1.ProofsLocallyConstantFactor` (similarity 1.0).
- Finding: branch cut over C: stated where x is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Power[Multiply[b., Power[x_, n_]], p_], x_symbol]
conditions: {FreeQ[{b, n, p}, x]}
result:     Multiply[Power[b, IntPart[p]], Power[Multiply[b, Power[x, n]], FracPart[p]], Power[Power[x, Multiply[n, FracPart[p]]], -1], Int[Power[x, Multiply[n, p]], x]]
```

## [C1.S1_1_2_1.ProofsLocallyConstantFactor](units/C1.S1_1_2_1.ProofsLocallyConstantFactor.md)

### 1.1.2.1 #1 `rule1` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rule1_v2_real`, `rule1_v2fractional_real` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.2.1 #1, `OSR.Rubi.S1_1_2_1.rule1_v2fractional_complex` in `OSR.Rubi.C1.S1_1_2_1.ProofsLocallyConstantFactor` (similarity 1.0).
- Finding: branch cut over C: stated where x is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Power[Multiply[b., Power[x_, 2]], p_], x_symbol]
conditions: {FreeQ[{b, p}, x]}
result:     Star[Multiply[Power[b, IntPart[p]], Power[Multiply[b, Power[x, 2]], FracPart[p]], Power[Power[x, Multiply[2, FracPart[p]]], -1]], Int[Power[x, Multiply[2, p]], x]]
```

## [C4.S4_1_0_3.Proofs](units/C4.S4_1_0_3.Proofs.md)

### 4.1.0.3 #1 `rule1` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule1_real`, `rule1_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Closest proved rule: 4.1.0.1 #20, `OSR.Rubi.S4_1_0_1.rule20_fractional_real` in `OSR.Rubi.C4.S4_1_0_1.Proofs1` (similarity 0.85).
- Finding: complex: not proved; transc1#csc (csc z = 1/sin z) and transc1#sec (sec z = 1/cos z) are interpreted over ℂ as in the CMP; no complex proof is given yet.

```
pattern:    Int[Multiply[Power[Multiply[a., csc[Add[e., Multiply[f., x_]]]], m_], Power[Multiply[b., sec[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, m, n}, x], EqQ[Add[m, n, Multiply[-1, 2]], 0], NeQ[n, 1]}
result:     Multiply[a, b, Power[Multiply[a, Csc[Add[e, Multiply[f, x]]]], Add[m, Multiply[-1, 1]]], Power[Multiply[b, Sec[Add[e, Multiply[f, x]]]], Add[n, Multiply[-1, 1]]], Power[Multiply[f, Add[n, Multiply[-1, 1]]], -1]]
```

## [C1.S1_1_1_1.ProofsLocallyConstantFactor](units/C1.S1_1_1_1.ProofsLocallyConstantFactor.md)

### 1.1.1.1 #40 `rule40` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rule40_v2_real`, `rule40_v2fractional_real` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.1 #40, `OSR.Rubi.S1_1_1_1.rule40_v2fractional_complex` in `OSR.Rubi.C1.S1_1_1_1.ProofsLocallyConstantFactor` (similarity 1.0).
- Finding: branch cut over C: stated where x is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[u., Power[Multiply[a., Power[x_, m_]], p_]], x_symbol]
conditions: {FreeQ[{a, m, p}, x], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[a, IntPart[p]], Power[Multiply[a, Power[x, m]], FracPart[p]], Power[Power[x, Multiply[m, FracPart[p]]], -1]], Int[Multiply[u, Power[x, Multiply[m, p]]], x]]
```

## [C1.S1_1_2_9.Proofs3](units/C1.S1_1_2_9.Proofs3.md)

### 1.1.2.9 #63 `rule63` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule63_real`, `rule63_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.4 #15, `OSR.Rubi.S1_2_1_4List.listRule15_fractional_real` in `OSR.Rubi.C1.S1_2_1_4List.Proofs1` (similarity 0.89).
- Finding: nonzero: RUBI's pattern cannot match with d = 0 or e = 0 or m = 0 or g = 0 or n = 0 or a = 0 or c = 0 or p = 0, because Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the conditions d ≠ 0, e ≠ 0, m ≠ 0, g ≠ 0, n ≠ 0, a ≠ 0, c ≠ 0, p ≠ 0, which R…

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, g, m, n, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[m, p], 0], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], NeQ[Add[m, Multiply[-1, n], Multiply[-1, 1]], 0]}
result:     Multiply[-1, e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[m, Multiply[-1, n], Multiply[-1, 1]]], -1]]
```

## [C4.S4_1_1_1.Proofs1](units/C4.S4_1_1_1.Proofs1.md)

### 4.1.1.1 #28 `rule28` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule28_real`, `rule28_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.1.1 #18, `OSR.Rubi.S4_1_1_1.rule18_real` in `OSR.Rubi.C4.S4_1_1_1.Proofs1` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., sin[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], GtQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NegQ[a]}
result:     With[{Set[q, Rt[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 2]]}, Add[Multiply[-1, x, Power[q, -1]], Multiply[-1, 2, Power[Multiply[d, q], -1], Atan[Multiply[b, Cos[Add[c, Multiply[d, x]]], Power[Add[a, Multiply[-1, q], Multiply[b, Sin[Add[c, Multiply[d, x]]]]], -1]]]]]]
```

## [C1.S1_1_4_4.ProofsLocallyConstantFactor](units/C1.S1_1_4_4.ProofsLocallyConstantFactor.md)

### 1.1.4.4 #4 `rule4` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rule4_v2_real`, `rule4_v2fractional_real` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (j, m, n, p): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.4.4 #4, `OSR.Rubi.S1_1_4_4.rule4_v2fractional_complex` in `OSR.Rubi.C1.S1_1_4_4.ProofsLocallyConstantFactor` (similarity 1.0).
- Finding: branch cut over C: stated where x is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[Power[Multiply[c_, x_], m.], Pq_, Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n_]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, j, m, n, p}, x], PolyQ[Pq, Power[x, n]], Not[IntegerQ[p]], NeQ[n, j], IntegerQ[Simplify[Multiply[j, Power[n, -1]]]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[Multiply[c, x], m], Power[Power[x, m], -1]], Int[Multiply[Power[x, m], Pq, Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], p]], x]]
```
