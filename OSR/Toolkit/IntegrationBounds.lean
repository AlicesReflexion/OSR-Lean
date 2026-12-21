module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_4_1.Proofs
public import OSR.Rubi.C1.S1_2_2_8.Stated
public import OSR.Rubi.C4.S4_1_12.Proofs4
public import OSR.Rubi.C4.S4_1_12.Stated
public import OSR.Rubi.C4.S4_1_2_1.Proofs4
public import OSR.Rubi.C4.S4_1_2_2.Proofs1
public import OSR.Rubi.C4.S4_1_5.Stated
public import OSR.Rubi.C4.S4_1_6.Stated
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_2.Proofs4
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.C4.S4_5_2_1.Proofs2
public import OSR.Rubi.C4.S4_5_2_2.Stated
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Rubi.C5.S5_1_2.Stated
public import OSR.Rubi.C5.S5_1_4.Stated
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C6.S6_1_12.Proofs2
public import OSR.Rubi.C6.S6_1_12.Proofs3
public import OSR.Rubi.C6.S6_1_12.Proofs4
public import OSR.Rubi.C6.S6_1_12.Stated
public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Rubi.C7.S7_2_3.Stated
public import OSR.Rubi.C7.S7_2_4.Stated
public import OSR.Rubi.C7.S7_2_5.Stated
public import OSR.Rubi.C7.S7_3_3List.Proofs
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rubi.C7.S7_3_6.Proofs2
public import OSR.Rubi.C7.S7_3_6.Proofs4
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Toolkit.LocalSimp.IntegrationBounds
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open Calculus

/-- Source rules whose original interval excludes every integer exponent in the pattern. -/
def outside : List (String × String) := [
  ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:12", "The full source interval 0 < p < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation."),
  ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38", "The full source interval 0 < p < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation."),
  ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:39", "The full source interval 0 < m < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation."),
  ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40", "The full source interval 0 < m < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation."),
  ("rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:24", "The full source interval 0 < m < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation."),
  ("rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):21", "The full source interval 0 < n < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation."),
  ("rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):23", "The full source interval 0 < m < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation."),
  ("rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):32", "The full source interval 0 < n < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation."),
  ("rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):36", "The full source interval 0 < m < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation."),
  ("rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):37", "The full source interval 0 < m < 1 excludes every integer exponent for the pattern; general noninteger powers require a different interpretation.")
]

/-- Earlier catalogue entries replaced or withdrawn after checking the full interval. -/
def integrationBounds_replaced : List String := [
  "integration.rubi_1_1_1_3_r12",
  "integration.rubi_1_1_1_4_r38",
  "integration.rubi_4_1_12_r83",
  "integration.rubi_4_1_12_r84",
  "integration.rubi_1_2_1_2_r39",
  "integration.rubi_1_2_1_2_r40",
  "integration.rubi_1_1_1_3_r12_nondegenerate",
  "integration.rubi_1_1_1_4_r38_nondegenerate",
  "integration.rubi_1_2_1_2_r39_nondegenerate",
  "integration.rubi_1_2_1_2_r40_nondegenerate",
  "integration.rubi_1_1_4_1_r11",
  "integration.rubi_6_1_12_r25",
  "integration.rubi_6_1_12_r26",
  "integration.rubi_6_1_12_r35",
  "integration.rubi_6_1_12_r36",
  "integration.rubi_6_1_12_r37",
  "integration.rubi_6_1_12_r38",
  "integration.rubi_6_1_12_r43",
  "integration.rubi_6_1_12_r44",
  "integration.rubi_6_1_12_r67",
  "integration.rubi_6_1_12_r68",
  "integration.rubi_4_3_3_1_r23",
  "integration.rubi_4_5_3_1_r32",
  "integration.rubi_4_5_3_1_r36",
  "integration.rubi_4_5_3_1_r37",
  "integration.rubi_4_5_1_2_r80",
  "integration.rubi_4_1_2_1_r88",
  "integration.rubi_4_1_1_2_r24",
  "integration.rubi_4_1_2_2_r3",
  "integration.rubi_4_5_1_2_r81",
  "integration.rubi_4_3_3_1_r21",
  "integration.rubi_7_3_6_r56",
  "integration.rubi_7_3_3_exp_r40",
  "integration.rubi_7_3_3_exp_r78",
  "integration.rubi_7_3_3_exp_r56",
  "integration.rubi_7_3_6_r40",
  "integration.rubi_7_3_6_r78",
  "integration.rubi_4_1_1_2_r24_nondegenerate",
  "integration.rubi_4_1_2_2_r3_nondegenerate",
  "integration.rubi_4_3_3_1_r21_nondegenerate",
  "integration.rubi_4_3_3_1_r23_nondegenerate",
  "integration.rubi_4_5_1_2_r80_nondegenerate",
  "integration.rubi_4_5_1_2_r81_nondegenerate",
  "integration.rubi_4_5_3_1_r32_nondegenerate",
  "integration.rubi_4_5_3_1_r36_nondegenerate",
  "integration.rubi_4_5_3_1_r37_nondegenerate",
  "integration.rubi_6_1_12_r37_nondegenerate",
  "integration.rubi_6_1_12_r38_nondegenerate",
  "integration.source_4_5_2_1_r39"
]

end

section
open Calculus

def Helpers.integrationBounds_part1 : List CEntry := [
  { rule := Rubi.S1_2_2_8.rule3_source, ruleDecl := ``Rubi.S1_2_2_8.rule3_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: q must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_2_2_8.rule4_source, ruleDecl := ``Rubi.S1_2_2_8.rule4_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: q must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_5.rule41_source, ruleDecl := ``Rubi.S4_1_5.rule41_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_5.rule43_source, ruleDecl := ``Rubi.S4_1_5.rule43_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n, p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_6.rule52_source, ruleDecl := ``Rubi.S4_1_6.rule52_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#sec (sec z = 1/cos z) is interpreted over ℂ as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_6.rule53_source, ruleDecl := ``Rubi.S4_1_6.rule53_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#csc (csc z = 1/sin z) is interpreted over ℂ as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_12.rule59_source, ruleDecl := ``Rubi.S4_1_12.rule59_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n, p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_12.rule60_source, ruleDecl := ``Rubi.S4_1_12.rule60_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n, p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_1_2.listRule26_source, ruleDecl := ``Rubi.S4_3_1_2.listRule26_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_4.rule20_source, ruleDecl := ``Rubi.S4_5_1_4.rule20_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#geq is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.integrationBounds_part2 : List CEntry := [
  { rule := Rubi.S4_5_2_2.rule7_source, ruleDecl := ``Rubi.S4_5_2_2.rule7_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_7_9.rule71_source, ruleDecl := ``Rubi.S4_7_9.rule71_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_7_9.rule72_source, ruleDecl := ``Rubi.S4_7_9.rule72_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S5_1_2.rule4_source, ruleDecl := ``Rubi.S5_1_2.rule4_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#arccos is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S5_1_4.rule6_source, ruleDecl := ``Rubi.S5_1_4.rule6_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#arccos is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S5_3_4.rule27_source, ruleDecl := ``Rubi.S5_3_4.rule27_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#geq and relation1#gt are interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S5_3_4.rule95_source, ruleDecl := ``Rubi.S5_3_4.rule95_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#geq and relation1#gt are interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S5_3_7.rule61_source, ruleDecl := ``Rubi.S5_3_7.rule61_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S5_3_7.rule63_source, ruleDecl := ``Rubi.S5_3_7.rule63_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#coth is interpreted over ℂ as cosh z / sinh z, as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S6_1_12.rule5_source, ruleDecl := ``Rubi.S6_1_12.rule5_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n, p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.integrationBounds_part3 : List CEntry := [
  { rule := Rubi.S6_1_12.rule6_source, ruleDecl := ``Rubi.S6_1_12.rule6_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n, p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S6_1_12.rule49_source, ruleDecl := ``Rubi.S6_1_12.rule49_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n, p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S6_1_12.rule50_source, ruleDecl := ``Rubi.S6_1_12.rule50_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n, p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S6_7_9.rule3_source, ruleDecl := ``Rubi.S6_7_9.rule3_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S6_7_9.rule73_source, ruleDecl := ``Rubi.S6_7_9.rule73_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S6_7_9.rule74_source, ruleDecl := ``Rubi.S6_7_9.rule74_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S6_7_9.rule76_source, ruleDecl := ``Rubi.S6_7_9.rule76_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S6_7_9.rule79_source, ruleDecl := ``Rubi.S6_7_9.rule79_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#coth is interpreted over ℂ as cosh z / sinh z, as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_2_3.rule16_source, ruleDecl := ``Rubi.S7_2_3.rule16_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: unsupported. The pinned registry has no complex interpretation for transc1#arccosh.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_2_4.rule2_source, ruleDecl := ``Rubi.S7_2_4.rule2_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: unsupported. The pinned registry has no complex interpretation for transc1#arccosh.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.integrationBounds_part4 : List CEntry := [
  { rule := Rubi.S7_2_4.rule5_source, ruleDecl := ``Rubi.S7_2_4.rule5_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: unsupported. The pinned registry has no complex interpretation for transc1#arccosh.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_2_4.rule39_source, ruleDecl := ``Rubi.S7_2_4.rule39_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: unsupported. The pinned registry has no complex interpretation for transc1#arccosh.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_2_4.rule40_source, ruleDecl := ``Rubi.S7_2_4.rule40_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m, n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: unsupported. The pinned registry has no complex interpretation for transc1#arccosh.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_2_5.rule1_source, ruleDecl := ``Rubi.S7_2_5.rule1_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: unsupported. The pinned registry has no complex interpretation for transc1#arccosh.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_4.rule27_source, ruleDecl := ``Rubi.S7_3_4.rule27_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_4.rule95_source, ruleDecl := ``Rubi.S7_3_4.rule95_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: p must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_4.rule140_source, ruleDecl := ``Rubi.S7_3_4.rule140_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: n must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_7.rule37_source, ruleDecl := ``Rubi.S7_3_7.rule37_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); transc1#coth is interpreted over ℂ as cosh z / sinh z, as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_7.rule49_source, ruleDecl := ``Rubi.S7_3_7.rule49_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "independence: m must match explicit integers under the source integer guards, so their matches are independent of x.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_12.rule95, ruleDecl := ``Rubi.S4_1_12.rule95, proofs := [], unproved := [.real],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] }
]

def Helpers.integrationBounds_part5 : List CEntry := [
  { rule := Rubi.S4_1_12.rule96, ruleDecl := ``Rubi.S4_1_12.rule96, proofs := [], unproved := [.real],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S1_1_4_1.rule11, ruleDecl := ``Rubi.S1_1_4_1.rule11, proofs := [], unproved := [.real],
    findings := ["independence: j, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S6_1_12.rule27, ruleDecl := ``Rubi.S6_1_12.rule27, proofs := [], counterexamples := [(.real, ``Rubi.S6_1_12.rule27_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S6_1_12.rule28, ruleDecl := ``Rubi.S6_1_12.rule28, proofs := [], counterexamples := [(.real, ``Rubi.S6_1_12.rule28_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S6_1_12.rule37, ruleDecl := ``Rubi.S6_1_12.rule37, proofs := [], unproved := [.real],
    findings := ["independence: m, n, p are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S6_1_12.rule38, ruleDecl := ``Rubi.S6_1_12.rule38, proofs := [], unproved := [.real],
    findings := ["independence: m, n, p are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S6_1_12.rule39, ruleDecl := ``Rubi.S6_1_12.rule39, proofs := [], unproved := [.real],
    findings := ["independence: m, n, p are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S6_1_12.rule40, ruleDecl := ``Rubi.S6_1_12.rule40, proofs := [], unproved := [.real],
    findings := ["independence: m, n, p are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S6_1_12.rule47, ruleDecl := ``Rubi.S6_1_12.rule47, proofs := [], unproved := [.real],
    findings := ["independence: m, n, p are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S6_1_12.rule48, ruleDecl := ``Rubi.S6_1_12.rule48, proofs := [], unproved := [.real],
    findings := ["independence: m, n, p are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] }
]

def Helpers.integrationBounds_part6 : List CEntry := [
  { rule := Rubi.S6_1_12.rule75, ruleDecl := ``Rubi.S6_1_12.rule75, proofs := [], unproved := [.real],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S6_1_12.rule76, ruleDecl := ``Rubi.S6_1_12.rule76, proofs := [], unproved := [.real],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S4_5_1_2.rule81, ruleDecl := ``Rubi.S4_5_1_2.rule81, proofs := [], unproved := [.real],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S4_1_2_1.rule91, ruleDecl := ``Rubi.S4_1_2_1.rule91, proofs := [], counterexamples := [(.real, ``Rubi.S4_1_2_1.rule91_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S4_1_2_2.rule3_listRule3, ruleDecl := ``Rubi.S4_1_2_2.rule3_listRule3, proofs := [], unproved := [.real],
    findings := ["Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S4_5_1_2.rule82, ruleDecl := ``Rubi.S4_5_1_2.rule82, proofs := [], counterexamples := [(.real, ``Rubi.S4_5_1_2.rule82_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S7_3_3List.listRule56, ruleDecl := ``Rubi.S7_3_3List.listRule56, proofs := [], counterexamples := [(.real, ``Rubi.S7_3_3List.listRule56_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S7_3_6.rule42_exponential, ruleDecl := ``Rubi.S7_3_6.rule42_exponential, proofs := [], counterexamples := [(.real, ``Rubi.S7_3_6.rule42_exponential_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S7_3_6.rule84_exponential, ruleDecl := ``Rubi.S7_3_6.rule84_exponential, proofs := [], counterexamples := [(.real, ``Rubi.S7_3_6.rule84_exponential_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S7_3_3List.listRule56_exponential, ruleDecl := ``Rubi.S7_3_3List.listRule56_exponential, proofs := [], counterexamples := [(.real, ``Rubi.S7_3_3List.listRule56_exponential_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] }
]

def Helpers.integrationBounds_part7 : List CEntry := [
  { rule := Rubi.S7_3_6.rule42, ruleDecl := ``Rubi.S7_3_6.rule42, proofs := [], counterexamples := [(.real, ``Rubi.S7_3_6.rule42_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S7_3_6.rule84, ruleDecl := ``Rubi.S7_3_6.rule84, proofs := [], counterexamples := [(.real, ``Rubi.S7_3_6.rule84_counterexample_real)],
    findings := ["independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.", "The real witness satisfies both adjacent comparisons of the source interval.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] },
  { rule := Rubi.S4_5_2_1.rule40_source, ruleDecl := ``Rubi.S4_5_2_1.rule40_source, proofs := [], unproved := [.real],
    findings := ["Both adjacent comparisons of the source interval are required. Earlier evidence for the incomplete condition does not establish a status here.", "complex: not proved; the order predicate (relation1#gt or relation1#geq) is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet."] }
]

end

end OSR.Toolkit
