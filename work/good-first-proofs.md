# Good first proofs

Easy rules over ℝ in unclaimed units, each with a close proved rule to copy from. Claim the unit (the whole file) first; at most two picks per unit.

## [C5.S5_3_7.Proofs1](units/C5.S5_3_7.Proofs1.md)

### 5.3.7 #20 `rule20` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule20_real`, `rule20_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 5.3.7 #22, `OSR.Rubi.S5_3_7.rule22_fractional_real` in `OSR.Rubi.C5.S5_3_7.Proofs1` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], Acot[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], EqQ[Add[b, Power[c, 2]], 0]}
result:     Multiply[-1, Power[c, -1], Log[Acot[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]]]
```

## [C2.S2_3.Proofs1](units/C2.S2_3.Proofs1.md)

### 2.3 #7 `rule7` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule7_real`, `rule7_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, v): fully proved only under fractional_powers/1.
- Closest proved rule: 2.3 #6, `OSR.Rubi.S2_3.listRule6_fractional_real` in `OSR.Rubi.C2.S2_3.Proofs5` (similarity 0.81).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with its second batch of semantics (LinearQ, D and Coefficient of a linear term, form tests, user options) from the vendored rule list.

```
pattern:    Int[Multiply[Power[F_, v_], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
conditions: {FreeQ[{F, d, e, f, g, h, n}, x], LinearQ[v, x], EqQ[e, Multiply[f, h, Add[n, 1]]], EqQ[Multiply[g, h, Add[n, 1]], Multiply[D[v, x], e, Log[F]]], NeQ[n, -1]}
result:     Multiply[e, x, Power[F, v], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```

## [C1.S1_1_1_2.Proofs1](units/C1.S1_1_1_2.Proofs1.md)

### 1.1.1.2 #9 `rule9` (easy)

- Open: ℝ; ℝ unproved, ℂ unsupported. Task: prove or refute.
- Theorems to add: `rule9_real`, `rule9_fractional_real` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.2 #21, `OSR.Rubi.S1_1_1_2.listRule21_real` in `OSR.Rubi.C1.S1_1_1_2.Proofs3` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., x_]]], Sqrt[Add[c_, Multiply[d., x_]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], GtQ[a, 0], GtQ[Multiply[d, Power[b, -1]], 0]}
result:     Multiply[Acosh[Multiply[b, x, Power[a, -1]]], Power[Multiply[b, Sqrt[Multiply[d, Power[b, -1]]]], -1]]
```

## [C2.S2_3.Proofs1](units/C2.S2_3.Proofs1.md)

### 2.3 #8 `rule8` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule8_real`, `rule8_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, v): fully proved only under fractional_powers/1.
- Closest proved rule: 2.3 #7, `OSR.Rubi.S2_3.listRule7_fractional_real` in `OSR.Rubi.C2.S2_3.Proofs5` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with its second batch of semantics (LinearQ, D and Coefficient of a linear term, form tests, user options) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Power[F_, v_], Power[Log[Multiply[d., x_]], n.], Add[e_, Multiply[h., Add[f., Multiply[g., x_]], Log[Multiply[d., x_]]]]], x_symbol]
conditions: {FreeQ[{F, d, e, f, g, h, m, n}, x], LinearQ[v, x], EqQ[Multiply[e, Add[m, 1]], Multiply[f, h, Add[n, 1]]], EqQ[Multiply[g, h, Add[n, 1]], Multiply[D[v, x], e, Log[F]]], NeQ[n, -1]}
result:     Multiply[e, Power[x, Add[m, 1]], Power[F, v], Power[Log[Multiply[d, x]], Add[n, 1]], Power[Add[n, 1], -1]]
```

## [C1.S1_2_2_2.Proofs1](units/C1.S1_2_2_2.Proofs1.md)

### 1.2.2.2 #2 `rule2` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule2_real`, `rule2_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.2.2 #4, `OSR.Rubi.S1_2_2_2.rule4_nondegenerate_fractional_real` in `OSR.Rubi.C1.S1_2_2_2.Proofs1` (similarity 0.99).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m_], Power[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
conditions: {FreeQ[{b, c, d, m, p}, x], Not[IntegerQ[p]], EqQ[Add[m, Multiply[2, p], Multiply[-1, 1]], 0]}
result:     Multiply[Power[d, 3], Power[Multiply[d, x], Add[m, Multiply[-1, 3]]], Power[Add[Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[2, c, Add[p, 1]], -1]]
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

## [C5.S5_3_4.Proofs2](units/C5.S5_3_4.Proofs2.md)

### 5.3.4 #31 `rule31` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule31_real`, `rule31_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 5.3.4 #32, `OSR.Rubi.S5_3_4.rule32_fractional_real` in `OSR.Rubi.C5.S5_3_4.Proofs2` (similarity 0.95).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]]}
result:     Add[Multiply[b, Power[Multiply[c, d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Multiply[x, Add[a, Multiply[b, Atan[Multiply[c, x]]]], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]]]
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

## [C3.S3_1_2.Proofs](units/C3.S3_1_2.Proofs.md)

### 3.1.2 #1 `rule1_logLinearOverX` (easy)

- Open: ℝ; ℝ integer exponents only, ℂ refuted. Task: prove under fractional_powers/1 (the v1 proof covers integer exponents only).
- Theorems to add: `rule1_logLinearOverX_real`, `rule1_logLinearOverX_fractional_real` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only under fractional_powers/1.
- Closest proved rule: 3.1.2 #2, `OSR.Rubi.S3_1_2.rule2_nondegenerate_fractional_real` in `OSR.Rubi.C3.S3_1_2.Proofs` (similarity 0.88).
- Finding: matching: the optional wildcards a., b., c. and n. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], Power[x_, -1]], x_symbol]
conditions: {FreeQ[{a, b, c, n}, x]}
result:     Multiply[Power[Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], 2], Power[Multiply[2, b, n], -1]]
```

## [C4.S4_7_4.Proofs2](units/C4.S4_7_4.Proofs2.md)

### 4.7.4 #53 `rule53` (easy)

- Open: ℝ; ℝ unproved, ℂ unsupported. Task: prove or refute.
- Theorems to add: `rule53_real`, `rule53_fractional_real` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Closest proved rule: 4.7.4 #10, `OSR.Rubi.S4_7_4.rule10_fractional_real` in `OSR.Rubi.C4.S4_7_4.Proofs1` (similarity 0.77).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m.], sin[Add[c., Multiply[d., x_]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], Abs[Add[m, 2]]]}
result:     Multiply[-1, Add[m, 2], Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, 1]], Cos[Multiply[Add[m, 1], Add[a, Multiply[b, x]]]], Power[Multiply[d, e, Add[m, 1]], -1]]
```

## [C4.S4_3_1_2.Proofs1](units/C4.S4_3_1_2.Proofs1.md)

### 4.3.1.2 #8 `rule8` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule8_real`, `rule8_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Closest proved rule: 4.3.1.2 #4, `OSR.Rubi.S4_3_1_2.rule4_source_real` in `OSR.Rubi.C4.S4_3_1_2.Proofs1` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[d., sec[Add[e., Multiply[f., x_]]]], m.], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f, m, n}, x], EqQ[Add[Power[a, 2], Power[b, 2]], 0], EqQ[Simplify[Add[Multiply[m, Power[2, -1]], n, Multiply[-1, 1]]], 0]}
result:     Multiply[2, b, Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], m], Power[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], Add[n, Multiply[-1, 1]]], Power[Multiply[f, m], -1]]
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

## [C1.S1_1_2_3.Proofs1](units/C1.S1_1_2_3.Proofs1.md)

### 1.1.2.3 #18 `rule18` (easy)

- Open: ℝ, ℂ; ℝ integer exponents only, ℂ integer exponents only. Task: prove under fractional_powers/1 (the v1 proof covers integer exponents only).
- Theorems to add: `rule18_real`, `rule18_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.1.3.3 #13, `OSR.Rubi.S1_1_3_3.rule13_nondegenerate_fractional_real` in `OSR.Rubi.C1.S1_1_3_3.Proofs1` (similarity 0.97).
- Finding: scope: The nonproportionality and coefficient relation force a nonzero constant term whenever p is integral. They allow a=0 at p=-3/2. Lean evaluates the source powers with integer exponents.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], p.], Add[c_, Multiply[d., Power[x_, 2]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, p}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[a, d], Multiply[-1, b, c, Add[Multiply[2, p], 3]]], 0]}
result:     Multiply[c, x, Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[a, -1]]
```

## [C4.S4_3_1_2.Proofs1](units/C4.S4_3_1_2.Proofs1.md)

### 4.3.1.2 #3 `rule3` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule3_real`, `rule3_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Closest proved rule: 4.1.0.2 #17, `OSR.Rubi.S4_1_0_2.rule17_nondegenerate_fractional_real` in `OSR.Rubi.C4.S4_1_0_2.Proofs1` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[d., sec[Add[e., Multiply[f., x_]]]], m.], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f, m, n}, x], EqQ[Add[Power[a, 2], Power[b, 2]], 0], EqQ[Simplify[Add[m, n]], 0]}
result:     Multiply[b, Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], m], Power[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], n], Power[Multiply[a, f, m], -1]]
```

## [C1.S1_2_1_1.Proofs1](units/C1.S1_2_1_1.Proofs1.md)

### 1.2.1.1 #3 `listRule3` (easy)

- Open: ℝ, ℂ; ℝ integer exponents only, ℂ integer exponents only. Task: prove under fractional_powers/1 (the v1 proof covers integer exponents only).
- Theorems to add: `listRule3_real`, `listRule3_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.1 #16, `OSR.Rubi.S1_2_1_1.rule16_fractional_real` in `OSR.Rubi.C1.S1_2_1_1.Proofs1` (similarity 0.81).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
conditions: {FreeQ[{a, b, c, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[p, Multiply[-1, Power[2, -1]]]}
result:     Multiply[Add[b, Multiply[2, c, x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[2, c, Add[Multiply[2, p], 1]], -1]]
```

## [C1.S1_1_2_1.Proofs1](units/C1.S1_1_2_1.Proofs1.md)

### 1.1.2.1 #12 `rule12` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule12_real`, `rule12_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.1.1 #1, `OSR.Rubi.S1_2_1_1.rule1_nondegenerate_real` in `OSR.Rubi.C1.S1_2_1_1.Proofs1` (similarity 0.66).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], PosQ[Multiply[a, Power[b, -1]]]}
result:     Multiply[Rt[Multiply[a, Power[b, -1]], 2], Power[a, -1], Atan[Multiply[x, Power[Rt[Multiply[a, Power[b, -1]], 2], -1]]]]
```

## [C5.S5_1_5.Proofs4](units/C5.S5_1_5.Proofs4.md)

### 5.1.5 #13 `rule13` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule13_v2_real`, `rule13_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 5.1.5 #63, `OSR.Rubi.S5_1_5.rule63_fractional_real` in `OSR.Rubi.C5.S5_1_5.Proofs3` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, n}, x], PolynomialQ[Px, x]}
result:     Int[ExpandIntegrand[Multiply[Px, Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], x], x]
```

## [C5.S5_1_5.Proofs4](units/C5.S5_1_5.Proofs4.md)

### 5.1.5 #14 `rule14` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule14_v2_real`, `rule14_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 5.1.5 #64, `OSR.Rubi.S5_1_5.rule64_fractional_real` in `OSR.Rubi.C5.S5_1_5.Proofs3` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, n}, x], PolynomialQ[Px, x]}
result:     Int[ExpandIntegrand[Multiply[Px, Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], x], x]
```

## [C7.S7_1_5.Proofs3](units/C7.S7_1_5.Proofs3.md)

### 7.1.5 #7 `rule7` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule7_v2_real`, `rule7_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 7.1.5 #32, `OSR.Rubi.S7_1_5.rule32_fractional_real` in `OSR.Rubi.C7.S7_1_5.Proofs2` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, n}, x], PolynomialQ[Px, x]}
result:     Int[ExpandIntegrand[Multiply[Px, Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x], x]
```

## [C7.S7_2_5.Proofs3](units/C7.S7_2_5.Proofs3.md)

### 7.2.5 #7 `rule7` (easy)

- Open: ℝ; ℝ unproved, ℂ unsupported. Task: prove or refute.
- Theorems to add: `rule7_v2_real`, `rule7_v2fractional_real` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 7.2.5 #34, `OSR.Rubi.S7_2_5.rule34_fractional_real` in `OSR.Rubi.C7.S7_2_5.Proofs2` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, n}, x], PolyQ[Px, x]}
result:     Int[ExpandIntegrand[Multiply[Px, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x], x]
```

## [C1.S1_1_2_1.Proofs1](units/C1.S1_1_2_1.Proofs1.md)

### 1.1.2.1 #15 `rule15` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule15_real`, `rule15_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.1.1 #1, `OSR.Rubi.S1_2_1_1.rule1_nondegenerate_real` in `OSR.Rubi.C1.S1_2_1_1.Proofs1` (similarity 0.66).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], NegQ[Multiply[a, Power[b, -1]]]}
result:     Multiply[Rt[Multiply[-1, a, Power[b, -1]], 2], Power[a, -1], Atanh[Multiply[x, Power[Rt[Multiply[-1, a, Power[b, -1]], 2], -1]]]]
```

## [C1.S1_1_2_7.Proofs1](units/C1.S1_1_2_7.Proofs1.md)

### 1.1.2.7 #3 `rule3` (easy)

- Open: ℝ; ℝ integer exponents only, ℂ refuted. Task: prove under fractional_powers/1 (the v1 proof covers integer exponents only).
- Theorems to add: `rule3_real`, `rule3_fractional_real` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.1.2 #10, `OSR.Rubi.S1_2_1_2.listRule10_nondegenerate_fractional_real` in `OSR.Rubi.C1.S1_2_1_2.Proofs4` (similarity 1.0).
- Finding: scope: The affine weighted reciprocal uses the same power 3/2 in the input; its native primitive divides by a*b. Lean evaluates the source powers with integer exponents.

```
pattern:    Int[Multiply[Add[c_, Multiply[d., x_]], Power[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x]}
result:     Multiply[-1, Add[Multiply[a, d], Multiply[-1, b, c, x]], Power[Multiply[a, b, Sqrt[Add[a, Multiply[b, Power[x, 2]]]]], -1]]
```

## [C4.S4_1_11.Proofs](units/C4.S4_1_11.Proofs.md)

### 4.1.11 #1 `rule1` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule1_real`, `rule1_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.11 #5, `OSR.Rubi.S4_1_11.rule5_fractional_real` in `OSR.Rubi.C4.S4_1_11.Proofs` (similarity 0.9).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, n_]]], p.], Sin[Add[c., Multiply[d., x_]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, n}, x], IGtQ[p, 0]}
result:     Int[ExpandIntegrand[Sin[Add[c, Multiply[d, x]]], Power[Add[a, Multiply[b, Power[x, n]]], p], x], x]
```

## [C1.S1_1_1_3.Proofs3](units/C1.S1_1_1_3.Proofs3.md)

### 1.1.1.3 #58 `rule58` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule58_real`, `rule58_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.3 #1, `OSR.Rubi.S1_1_1_3.rule1_fractional_real` in `OSR.Rubi.C1.S1_1_1_3.Proofs1` (similarity 0.89).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n_], Power[Multiply[f., x_], p_]], x_]
conditions: {FreeQ[{a, b, c, d, f, m, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[n, m], GtQ[a, 0], GtQ[c, 0]}
result:     Int[Multiply[Power[Add[Multiply[a, c], Multiply[b, d, Power[x, 2]]], m], Power[Multiply[f, x], p]], x]
```

## [C7.S7_1_5.Proofs3](units/C7.S7_1_5.Proofs3.md)

### 7.1.5 #11 `rule11` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule11_v2_real`, `rule11_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a `_v2_` proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 7.1.5 #3, `OSR.Rubi.S7_1_5.rule3_fractional_real` in `OSR.Rubi.C7.S7_1_5.Proofs1` (similarity 0.94).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], m.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], PolynomialQ[Px, x], IGtQ[n, 0], IntegerQ[m]}
result:     Int[ExpandIntegrand[Multiply[Px, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x], x]
```

## [C7.S7_2_5.Proofs3](units/C7.S7_2_5.Proofs3.md)

### 7.2.5 #11 `rule11` (easy)

- Open: ℝ; ℝ unproved, ℂ unsupported. Task: prove or refute.
- Theorems to add: `rule11_v2_real`, `rule11_v2fractional_real` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a `_v2_` proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 7.2.5 #3, `OSR.Rubi.S7_2_5.rule3_fractional_real` in `OSR.Rubi.C7.S7_2_5.Proofs1` (similarity 0.94).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, x], IGtQ[n, 0], IntegerQ[m]}
result:     Int[ExpandIntegrand[Multiply[Px, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x], x]
```

## [C1.S1_2_1_4List.Proofs1](units/C1.S1_2_1_4List.Proofs1.md)

### 1.2.1.4 #16 `listRule16` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule16_real`, `listRule16_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.1.4 #15, `OSR.Rubi.S1_2_1_4List.listRule15_fractional_real` in `OSR.Rubi.C1.S1_2_1_4List.Proofs1` (similarity 0.94).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0], EqQ[Add[m, Multiply[-1, n], Multiply[-1, 2]], 0]}
result:     Multiply[-1, Power[e, 2], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[n, 1], Add[Multiply[c, e, f], Multiply[c, d, g], Multiply[-1, b, e, g]]], -1]]
```

## [C4.S4_1_1_1.Proofs1](units/C4.S4_1_1_1.Proofs1.md)

### 4.1.1.1 #27 `rule27` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule27_real`, `rule27_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.1.1 #18, `OSR.Rubi.S4_1_1_1.rule18_nondegenerate_real` in `OSR.Rubi.C4.S4_1_1_1.Proofs1` (similarity 0.74).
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

## [C4.S4_1_12.Proofs5](units/C4.S4_1_12.Proofs5.md)

### 4.1.12 #17 `rule17` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule17_v2_real`, `rule17_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.12 #19, `OSR.Rubi.S4_1_12.rule19_fractional_real` in `OSR.Rubi.C4.S4_1_12.Proofs1` (similarity 0.9).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Power[Add[a., Multiply[b., Sin[Add[c., Multiply[d., Power[Add[e., Multiply[f., x_]], n_]]]]]], p_], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, n}, x], IGtQ[p, 1]}
result:     Int[ExpandTrigReduce[Power[Add[a, Multiply[b, Sin[Add[c, Multiply[d, Power[Add[e, Multiply[f, x]], n]]]]]], p], x], x]
```

## [C4.S4_1_12.Proofs5](units/C4.S4_1_12.Proofs5.md)

### 4.1.12 #18 `rule18` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule18_v2_real`, `rule18_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.12 #20, `OSR.Rubi.S4_1_12.rule20_fractional_real` in `OSR.Rubi.C4.S4_1_12.Proofs1` (similarity 0.9).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Power[Add[a., Multiply[b., Cos[Add[c., Multiply[d., Power[Add[e., Multiply[f., x_]], n_]]]]]], p_], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, n}, x], IGtQ[p, 1]}
result:     Int[ExpandTrigReduce[Power[Add[a, Multiply[b, Cos[Add[c, Multiply[d, Power[Add[e, Multiply[f, x]], n]]]]]], p], x], x]
```

## [C1.S1_2_1_3List.Proofs4](units/C1.S1_2_1_3List.Proofs4.md)

### 1.2.1.3 #69 `listRule69` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule69_v2_real`, `listRule69_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.3 #39, `OSR.Rubi.S1_2_1_3List.listRule39_fractional_real` in `OSR.Rubi.C1.S1_2_1_3List.Proofs2` (similarity 0.96).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a_, Multiply[c., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[RationalQ[m]]}
result:     Int[ExpandIntegrand[Power[Add[d, Multiply[e, x]], m], Multiply[Add[f, Multiply[g, x]], Power[Add[a, Multiply[c, Power[x, 2]]], -1]], x], x]
```

## [C1.S1_1_1_2.Proofs2](units/C1.S1_1_1_2.Proofs2.md)

### 1.1.1.2 #30 `rule30` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule30_real`, `rule30_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.2 #22, `OSR.Rubi.S1_1_1_2.listRule22_source_real` in `OSR.Rubi.C1.S1_1_1_2.Proofs3` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a., Multiply[b., x_]]], Sqrt[Add[c_, Multiply[d., x_]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[b, d], 0], GtQ[Add[a, c], 0]}
result:     Int[Multiply[1, Power[Sqrt[Add[Multiply[a, c], Multiply[-1, b, Add[a, Multiply[-1, c]], x], Multiply[-1, Power[b, 2], Power[x, 2]]]], -1]], x]
```

## [C4.S4_3_7.Proofs2](units/C4.S4_3_7.Proofs2.md)

### 4.3.7 #1 `rule1` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule1_v2_real`, `rule1_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.7 #6, `OSR.Rubi.S4_3_7.rule6_fractional_real` in `OSR.Rubi.C4.S4_3_7.Proofs` (similarity 0.77).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., Power[tan[Add[e., Multiply[f., x_]]], 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, p}, x], EqQ[a, b]}
result:     Int[ActivateTrig[Multiply[u, Power[Multiply[a, Power[sec[Add[e, Multiply[f, x]]], 2]], p]]], x]
```

## [C1.S1_1_2_3.Proofs1](units/C1.S1_1_2_3.Proofs1.md)

### 1.1.2.3 #16 `rule16` (easy)

- Open: ℝ, ℂ; ℝ integer exponents only, ℂ integer exponents only. Task: prove under fractional_powers/1 (the v1 proof covers integer exponents only).
- Theorems to add: `rule16_real`, `rule16_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p, q): fully proved only under fractional_powers/1.
- Closest proved rule: 1.1.3.3 #10, `OSR.Rubi.S1_1_3_3.rule10_nondegenerate_fractional_real` in `OSR.Rubi.C1.S1_1_3_3.Proofs1` (similarity 1.0).
- Finding: scope: The exponent relation 2(p+q+2)+1=0 is incompatible with p and q both integers. Lean evaluates the source powers with integer exponents.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], p_], Power[Add[c_, Multiply[d., Power[x_, 2]]], q_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, p, q}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[2, Add[p, q, 2]], 1], 0], EqQ[Add[Multiply[a, d, Add[p, 1]], Multiply[b, c, Add[q, 1]]], 0]}
result:     Multiply[x, Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[q, 1]], Power[Multiply[a, c], -1]]
```

## [C4.S4_1_7.Proofs4](units/C4.S4_1_7.Proofs4.md)

### 4.1.7 #8 `rule8` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule8_v2_real`, `rule8_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.7 #48, `OSR.Rubi.S4_1_7.rule48_fractional_real` in `OSR.Rubi.C4.S4_1_7.Proofs2` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., Power[sin[Add[e., Multiply[f., x_]]], 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, p}, x], EqQ[Add[a, b], 0]}
result:     Int[ActivateTrig[Multiply[u, Power[Multiply[a, Power[cos[Add[e, Multiply[f, x]]], 2]], p]]], x]
```

## [C4.S4_5_7.Proofs3](units/C4.S4_5_7.Proofs3.md)

### 4.5.7 #2 `rule2` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule2_v2_real`, `rule2_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.7 #12, `OSR.Rubi.S4_5_7.rule12_fractional_real` in `OSR.Rubi.C4.S4_5_7.Proofs1` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., Power[sec[Add[e., Multiply[f., x_]]], 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, p}, x], EqQ[Add[a, b], 0]}
result:     Int[ActivateTrig[Multiply[u, Power[Multiply[b, Power[tan[Add[e, Multiply[f, x]]], 2]], p]]], x]
```

## [C3.S3_3.Proofs4](units/C3.S3_3.Proofs4.md)

### 3.3 #29 `rule29` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule29_v2_real`, `rule29_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 3.3 #1, `OSR.Rubi.S3_3.rule1_nondegenerate_fractional_real` in `OSR.Rubi.C3.S3_3.Proofs1` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Polyx_, Power[Add[a., Multiply[b., Log[Multiply[c., Power[Add[d_, Multiply[e., x_]], n.]]]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, n, p}, x], PolynomialQ[Polyx, x]}
result:     Int[ExpandIntegrand[Multiply[Polyx, Power[Add[a, Multiply[b, Log[Multiply[c, Power[Add[d, Multiply[e, x]], n]]]]], p]], x], x]
```

## [C1.S1_2_3_4.Proofs1](units/C1.S1_2_3_4.Proofs1.md)

### 1.2.3.4 #22 `rule22` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule22_real`, `rule22_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n2, q): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.3.4 #74, `OSR.Rubi.S1_2_3_4.rule74_fractional_real` in `OSR.Rubi.C1.S1_2_3_4.Proofs3` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, m, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[n, 0], IGtQ[p, 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x], x]
```

## [C1.S1_2_3_4.Proofs2](units/C1.S1_2_3_4.Proofs2.md)

### 1.2.3.4 #46 `rule46` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule46_real`, `rule46_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n2): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.3.4 #48, `OSR.Rubi.S1_2_3_4.rule48_fractional_real` in `OSR.Rubi.C1.S1_2_3_4.Proofs2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, m}, x], EqQ[n2, Multiply[2, n]], IGtQ[n, 0], IntegerQ[q], IntegerQ[m]}
result:     Int[ExpandIntegrand[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], -1]], x], x]
```

## [C1.S1_2_3_4.Proofs6](units/C1.S1_2_3_4.Proofs6.md)

### 1.2.3.4 #84 `listRule84` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule84_real`, `listRule84_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, n2, p, q): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.3.4 #74, `OSR.Rubi.S1_2_3_4.rule74_fractional_real` in `OSR.Rubi.C1.S1_2_3_4.Proofs3` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], Or[IGtQ[p, 0], IGtQ[q, 0]]}
result:     Int[ExpandIntegrand[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x], x]
```

## [C1.S1_2_1_3List.Proofs4](units/C1.S1_2_1_3List.Proofs4.md)

### 1.2.1.3 #68 `listRule68` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `listRule68_v2_real`, `listRule68_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.3 #38, `OSR.Rubi.S1_2_1_3List.listRule38_fractional_real` in `OSR.Rubi.C1.S1_2_1_3List.Proofs2` (similarity 0.98).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[RationalQ[m]]}
result:     Int[ExpandIntegrand[Power[Add[d, Multiply[e, x]], m], Multiply[Add[f, Multiply[g, x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x], x]
```

## [C4.S4_1_13.Proofs3](units/C4.S4_1_13.Proofs3.md)

### 4.1.13 #5 `rule5` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule5_v2_real`, `rule5_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a `_v2_` proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.13 #1, `OSR.Rubi.S4_1_13.rule1_nondegenerate_real` in `OSR.Rubi.C4.S4_1_13.Proofs1` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Power[Sin[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], n_], x_symbol]
conditions: {FreeQ[{a, b, c}, x], IGtQ[n, 1]}
result:     Int[ExpandTrigReduce[Power[Sin[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], n], x], x]
```

## [C4.S4_1_1_1.Proofs1](units/C4.S4_1_1_1.Proofs1.md)

### 4.1.1.1 #28 `rule28` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule28_real`, `rule28_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.1.1 #18, `OSR.Rubi.S4_1_1_1.rule18_nondegenerate_real` in `OSR.Rubi.C4.S4_1_1_1.Proofs1` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., sin[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], GtQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NegQ[a]}
result:     With[{Set[q, Rt[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 2]]}, Add[Multiply[-1, x, Power[q, -1]], Multiply[-1, 2, Power[Multiply[d, q], -1], Atan[Multiply[b, Cos[Add[c, Multiply[d, x]]], Power[Add[a, Multiply[-1, q], Multiply[b, Sin[Add[c, Multiply[d, x]]]]], -1]]]]]]
```

## [C1.S1_2_3_4.Proofs8](units/C1.S1_2_3_4.Proofs8.md)

### 1.2.3.4 #94 `rule94` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule94_v2_real`, `rule94_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, n2, p, q): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.3.4 #74, `OSR.Rubi.S1_2_3_4.rule74_fractional_real` in `OSR.Rubi.C1.S1_2_3_4.Proofs3` (similarity 0.97).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], Not[RationalQ[n]], Or[IGtQ[p, 0], IGtQ[q, 0]]}
result:     Int[ExpandIntegrand[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x], x]
```

## [C2.S2_3.Proofs6](units/C2.S2_3.Proofs6.md)

### 2.3 #80 `rule80` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule80_v2_real`, `rule80_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (d, e, g, n): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 2.3 #78, `OSR.Rubi.S2_3.rule78_fractional_real` in `OSR.Rubi.C2.S2_3.Proofs4` (similarity 0.92).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[u_, m.], Power[F_, Multiply[g., Power[Add[d., Multiply[e., x_]], n.]]], Power[Add[a_, Multiply[c_, Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{F, a, c, d, e, g, n}, x], PolynomialQ[u, x], IntegerQ[m]}
result:     Int[ExpandIntegrand[Power[F, Multiply[g, Power[Add[d, Multiply[e, x]], n]]], Multiply[Power[u, m], Power[Add[a, Multiply[c, Power[x, 2]]], -1]], x], x]
```

## [C1.S1_2_3_4.Proofs3](units/C1.S1_2_3_4.Proofs3.md)

### 1.2.3.4 #64 `rule64` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule64_real`, `rule64_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n2, q): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.3.4 #48, `OSR.Rubi.S1_2_3_4.rule48_fractional_real` in `OSR.Rubi.C1.S1_2_3_4.Proofs2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q_], Power[Add[a_, Multiply[c., Power[x_, n2.]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, m, q, n}, x], EqQ[n2, Multiply[2, n]], IGtQ[n, 0], Not[IntegerQ[q]], Not[IntegerQ[m]]}
result:     Int[ExpandIntegrand[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q]], Multiply[1, Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], -1]], x], x]
```

## [C1.S1_4_1.Proofs1](units/C1.S1_4_1.Proofs1.md)

### 1.4.1 #13 `rule13` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule13_real`, `rule13_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.4.1 #2, `OSR.Rubi.S1_4_1.rule2_nondegenerate_fractional_real` in `OSR.Rubi.C1.S1_4_1.Proofs1` (similarity 0.76).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., v_]], m_], Power[Add[c_, Multiply[d., v_]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, m, n}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], GtQ[Multiply[b, Power[d, -1]], 0], Not[Or[IntegerQ[m], IntegerQ[n]]]}
result:     Star[Power[Multiply[b, Power[d, -1]], m], Int[Multiply[u, Power[Add[c, Multiply[d, v]], Add[m, n]]], x]]
```

## [C4.S4_1_12.Proofs1](units/C4.S4_1_12.Proofs1.md)

### 4.1.12 #21 `rule21` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule21_real`, `rule21_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.12 #19, `OSR.Rubi.S4_1_12.rule19_fractional_real` in `OSR.Rubi.C4.S4_1_12.Proofs1` (similarity 0.69).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with its second batch of semantics (LinearQ, D and Coefficient of a linear term, form tests, user options) from the vendored rule list.

```
pattern:    Int[Power[Add[a., Multiply[b., Sin[Add[c., Multiply[d., Power[u_, n_]]]]]], p.], x_symbol]
conditions: {FreeQ[{a, b, c, d, n, p}, x], LinearQ[u, x], Not[LinearMatchQ[u, x]]}
result:     Int[Power[Add[a, Multiply[b, Sin[Add[c, Multiply[d, Power[ExpandToSum[u, x], n]]]]]], p], x]
```

## [C1.S1_1_2_4.Proofs4](units/C1.S1_1_2_4.Proofs4.md)

### 1.1.2.4 #30 `rule30` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule30_v2_real`, `rule30_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.2.4 #64, `OSR.Rubi.S1_1_2_4.rule64_fractional_real` in `OSR.Rubi.C1.S1_1_2_4.Proofs3` (similarity 0.89).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_], Power[Add[c_, Multiply[d., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IGtQ[p, 0], Or[Or[IntegerQ[m], IGtQ[Multiply[2, Add[m, 1]], 0]], Not[RationalQ[m]]]}
result:     Int[ExpandIntegrand[Multiply[Power[Multiply[e, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Add[c, Multiply[d, Power[x, 2]]], -1]], x], x]
```

## [C1.S1_1_1_2.Proofs1](units/C1.S1_1_1_2.Proofs1.md)

### 1.1.1.2 #1 `rule1` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule1_real`, `rule1_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.2 #21, `OSR.Rubi.S1_1_1_2.rule21_fractional_real` in `OSR.Rubi.C1.S1_1_1_2.Proofs1` (similarity 0.75).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., x_]], m.], Power[Add[c_, Multiply[d., x_]], n.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, m, n}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[m], Not[And[IntegerQ[n], SimplerQ[Add[a, Multiply[b, x]], Add[c, Multiply[d, x]]]]]}
result:     Star[Power[Multiply[b, Power[d, -1]], m], Int[Multiply[u, Power[Add[c, Multiply[d, x]], Add[m, n]]], x]]
```

## [C2.S2_3.Proofs4](units/C2.S2_3.Proofs4.md)

### 2.3 #97 `rule97` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule97_real`, `rule97_complex` (or `_fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, v): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 2.3 #41, `OSR.Rubi.S2_3.rule41_nondegenerate_fractional_real` in `OSR.Rubi.C2.S2_3.Proofs2` (similarity 0.82).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Multiply[a., Power[F_, v_]], n_]], x_symbol]
conditions: {FreeQ[{F, a, n}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Multiply[a, Power[F, v]], n], Power[Power[F, Multiply[n, v]], -1]], Int[Multiply[u, Power[F, Multiply[n, v]]], x]]
```

## [C4.S4_1_7.Proofs4](units/C4.S4_1_7.Proofs4.md)

### 4.1.7 #7 `rule7` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule7_v2_real`, `rule7_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a `_v2_` proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.7 #48, `OSR.Rubi.S4_1_7.rule48_fractional_real` in `OSR.Rubi.C4.S4_1_7.Proofs2` (similarity 0.69).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., Power[sin[Add[e., Multiply[f., x_]]], 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, p}, x], EqQ[Add[a, b], 0], IntegerQ[p]}
result:     Star[Power[a, p], Int[ActivateTrig[Multiply[u, Power[cos[Add[e, Multiply[f, x]]], Multiply[2, p]]]], x]]
```

## [C4.S4_5_7.Proofs3](units/C4.S4_5_7.Proofs3.md)

### 4.5.7 #1 `rule1` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule1_v2_real`, `rule1_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a `_v2_` proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.7 #12, `OSR.Rubi.S4_5_7.rule12_fractional_real` in `OSR.Rubi.C4.S4_5_7.Proofs1` (similarity 0.69).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., Power[sec[Add[e., Multiply[f., x_]]], 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, p}, x], EqQ[Add[a, b], 0], IntegerQ[p]}
result:     Star[Power[b, p], Int[ActivateTrig[Multiply[u, Power[tan[Add[e, Multiply[f, x]]], Multiply[2, p]]]], x]]
```

## [C1.S1_1_3_4.Proofs5](units/C1.S1_1_3_4.Proofs5.md)

### 1.1.3.4 #21 `rule21` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule21_v2_real`, `rule21_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.4 #72, `OSR.Rubi.S1_1_3_4.rule72_fractional_real` in `OSR.Rubi.C1.S1_1_3_4.Proofs3` (similarity 0.88).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IGtQ[n, 0], IGtQ[p, 0], Or[Or[IntegerQ[m], IGtQ[Multiply[2, Add[m, 1]], 0]], Not[RationalQ[m]]]}
result:     Int[ExpandIntegrand[Multiply[Power[Multiply[e, x], m], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[c, Multiply[d, Power[x, n]]], -1]], x], x]
```

## [C2.S2_3.Proofs6](units/C2.S2_3.Proofs6.md)

### 2.3 #33 `rule33` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rule33_v2_real`, `rule33_v2_complex` (or `_v2fractional_`, `_counterexample_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (a, b, c, d, n): fully proved only with a `_v2fractional_` proof.
- Result has 1 residual integral(s).
- Closest proved rule: 2.3 #50, `OSR.Rubi.S2_3.rule50_fractional_real` in `OSR.Rubi.C2.S2_3.Proofs2` (similarity 0.7).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[F_, Add[a., Multiply[b., Power[Add[c., Multiply[d., x_]], n_]]]]], x_symbol]
conditions: {FreeQ[{F, a, b, c, d, n}, x], PolynomialQ[Px, x]}
result:     Int[ExpandLinearProduct[Power[F, Add[a, Multiply[b, Power[Add[c, Multiply[d, x]], n]]]], Px, c, d, x], x]
```
