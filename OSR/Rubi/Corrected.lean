module

public import OSR.Rubi.Corrected.Trigonometric
public import OSR.Rubi.Corrected.Trinomial
public import OSR.Rubi.Corrected.InverseExponential

@[expose] public section

/-!
# Corrected forms of stated Rubi rules

Corrected variants (V1-R-005g) of mechanically stated Rubi rules whose replacement or
conditions are wrong as Rubi writes them. Each keeps the parent's identifier with
`_corrected` appended, its pattern and legacy identifier, and is proved on its own, in v1
or under the extension `fractional_powers/1` (`extensionEntries`, listed in
`OSR/FractionalPower/Catalog.lean`). A `corrected:` finding names the parent and states the
change; the parent stays stated.
-/

namespace OSR.Rubi.Corrected

open OSR OSR.Calculus OSR.IntegrationFindings

/-- The finding of a rule whose v1 statement is vacuous: its conditions make `p` a
non-integer, and v1 reads powers at integer exponents only. -/
def fractionalFinding (p : String) : String :=
  "non-integer powers: the conditions require the exponent " ++ p ++ " not to be an integer; v1 " ++
    "interprets arith1#power at integer exponents only, so the integrand is never defined under " ++
    "v1 and a v1 proof would be vacuous. The rule is proved under fractional_powers/1."

/-- The corrected variants, as catalogue entries. -/
def entries : List CEntry := [
  { rule := r16c, ruleDecl := ``r16c,
    proofs := [(.real, ``r16c_real), (.complex, ``r16c_complex)], unproved := [],
    findings := ["corrected: corrects integration.rubi_4_1_0_2_r16, which is stated and unproved: the result gets the factor b^n, which Rubi's replacement omits (b is missing from its FreeQ list; the replacement is right only at b = 1), and the conditions NeQ[a, 0] and NeQ[f, 0] are added, which the residual integrand (a x)^(m - 1) at m ≤ 0 and the factor f^-1 need. The parent stays stated; this variant is proved on its own (Lean theorems OSR.Rubi.Corrected.r16c_real, OSR.Rubi.Corrected.r16c_complex).",
      recFinding,
      "independence: n is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.",
      optionalFinding "a., e., f., m., b. and n."] },
  { rule := r7c, ruleDecl := ``r7c, proofs := [], unproved := [.real, .complex],
    findings := ["corrected: corrects integration.rubi_1_2_4_2_r7, which is stated and unproved: the conditions EqQ[q, n - 1], which its replacement assumes (the rules before it in 1.2.4.2 state it), and NeQ[c, 0], the denominator of the result, are added. The parent stays stated; this variant is proved under fractional_powers/1 (Lean theorems OSR.Rubi.Corrected.r7c_real, OSR.Rubi.Corrected.r7c_complex).",
      recFinding,
      "independence: m, n, p, q, r are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.",
      "signs: RUBI's PosQ[u] and NegQ[u] are read on the values of the metavariables, as u > 0 and u < 0 (relation1#gt); RUBI also applies them to symbolic terms by their form, which the v1 conditions do not reproduce.",
      fractionalFinding "p",
      optionalFinding "m., a., q., b., n., c. and r."] },
  { rule := r43c, ruleDecl := ``r43c, proofs := [], unproved := [.real, .complex],
    findings := ["corrected: corrects integration.rubi_7_3_3_r43, which is stated and unproved: the residual integrand's ArcTanh[a*x] is replaced by ArcTanh[a + b x], the argument of the integrand, and NeQ[b, 0] is added (the replacement divides by b^2). The parent stays stated; this variant is proved over ℂ under fractional_powers/1 (Lean theorem OSR.Rubi.Corrected.r43c_complex).",
      "domain: over ℝ the conditions make c + d x + e x^2 a negative multiple of 1 - (a + b x)^2, which is positive where artanh(a + b x) is defined, so the integrand is never defined and a real proof would be vacuous.",
      recFinding,
      "independence: u is not in the v0.1 FreeQ list and no condition constrains it; the v1 rule declares it independent of x, so it states only the instances where it does not depend on x.",
      fractionalFinding "p",
      optionalFinding "u., d., e., p., n. and b."] },
  { rule := r81c, ruleDecl := ``r81c, proofs := [], unproved := [.real, .complex],
    findings := ["corrected: corrects integration.rubi_7_3_3_r81, which is stated and unproved: the residual integrand's ArcCoth[a*x] is replaced by ArcCoth[a + b x] (stated as artanh((a + b x)^-1)), the factor 1 - (a + b x)^2 of the residual integrand and of the coefficient by (a + b x)^2 - 1, and NeQ[b, 0] is added. The conditions make c + d x + e x^2 = (e/b^2)((a + b x)^2 - 1) with e/b^2 > 0, so the new factor's power is defined wherever the integrand's is; 1 - (a + b x)^2 is negative on the real domain of arccoth, where its non-integer power is undefined (over ℂ too: the extension's power excludes the cut). The parent stays stated; this variant is proved under fractional_powers/1 (Lean theorems OSR.Rubi.Corrected.r81c_real, OSR.Rubi.Corrected.r81c_complex).",
      recFinding,
      "independence: u is not in the v0.1 FreeQ list and no condition constrains it; the v1 rule declares it independent of x, so it states only the instances where it does not depend on x.",
      fractionalFinding "p",
      optionalFinding "u., d., e., p., n. and b."] },
  { rule := r39c, ruleDecl := ``r39c, proofs := [], unproved := [.real, .complex],
    findings := ["corrected: corrects integration.rubi_5_3_6_r39, which is stated and unproved: the residual integrand's ArcTan[a*x] is replaced by ArcTan[a + b x], the factor 1 + (a + b x)^2 of the residual integrand and of the coefficient by -(1 + (a + b x)^2), and NeQ[b, 0] is added. The conditions make c + d x + e x^2 = (-e/b^2)(-(1 + (a + b x)^2)) with -e/b^2 > 0, so the new factor's power is defined wherever the integrand's is; the power of 1 + (a + b x)^2 is undefined there over ℂ when that factor is a negative real. The parent stays stated; this variant is proved over ℂ under fractional_powers/1 (Lean theorem OSR.Rubi.Corrected.r39c_complex).",
      "domain: over ℝ the conditions make c + d x + e x^2 a negative multiple of 1 + (a + b x)^2, so the integrand is never defined and a real proof would be vacuous.",
      recFinding,
      "independence: u is not in the v0.1 FreeQ list and no condition constrains it; the v1 rule declares it independent of x, so it states only the instances where it does not depend on x.",
      fractionalFinding "p",
      optionalFinding "u., d., e., p., n. and b."] }]

/-- The proofs under `fractional_powers/1`, for `OSR.FractionalPower.catalog`. -/
def extensionEntries : List (CRule × Lean.Name × List (Domain × Lean.Name)) := [
  (r7c, ``r7c, [(.real, ``r7c_real), (.complex, ``r7c_complex)]),
  (r43c, ``r43c, [(.complex, ``r43c_complex)]),
  (r81c, ``r81c, [(.real, ``r81c_real), (.complex, ``r81c_complex)]),
  (r39c, ``r39c, [(.complex, ``r39c_complex)])]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.Rubi.Corrected
