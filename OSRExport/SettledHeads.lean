import OSR.Heads.AppellF1
import OSR.Heads.BesselJ
import OSR.Heads.CoshIntegral
import OSR.Heads.CosIntegral
import OSR.Heads.EllipticE
import OSR.Heads.EllipticPi
import OSR.Heads.Erfc
import OSR.Heads.Erfi
import OSR.Heads.ExpIntegralE
import OSR.Heads.FresnelC
import OSR.Heads.FresnelS
import OSR.Heads.Hypergeometric2F1
import OSR.Heads.HypergeometricPFQ
import OSR.Heads.Identity
import OSR.Heads.IncompleteGamma
import OSR.Heads.LogGamma
import OSR.Heads.LogIntegral
import OSR.Heads.PolyGamma
import OSR.Heads.ProductLog
import OSR.Heads.RePolyLog
import OSR.Heads.SinhIntegral
import OSR.Heads.SinIntegral
import OSR.Heads.Zeta
import OSR.MappingEvidence.Heads
import OSR.MappingEvidence.InverseFunctions
import OSR.MappingEvidence.SumDiff
import OSR.Toolkit.RePolyLogLimit

/-!
# The head symbols whose meaning is settled

A head symbol has its meaning in `OSR/Heads/`.  Its mapping is `provisional` until it has an entry here,
which says where the meaning comes from and what was checked.  There are two kinds:

* a **standard** meaning: `source` names the definition it follows (DLMF, an OpenMath CD, or the
  documentation of Mathematica), and the properties in `obligations` are proved;
* a **convention** of OSR (`convention := true`): the symbol is OSR's own, or OSR reads RUBI's test on
  values where RUBI looks at the form of an expression.  `source` says what the convention is.

"Settled" means that this project checked the meaning against the source.  It does not mean that
somebody outside the project reviewed it, and it does not mean that the conditions of a rule are as
weak as possible.

`openQuestions` has the heads that are not settled, each with the reason.
-/

namespace OSRExport

open OSR

/-- The evidence for the meaning of a head symbol. -/
structure SettledHead where
  symbol : OMSymbol
  domains : List Domain := [.real, .complex]
  /-- The meaning is OSR's own convention, not one that a source defines. -/
  convention : Bool := false
  /-- The definition that the meaning follows, or the convention in words. -/
  source : String
  /-- Whether `scripts/check_definitions.py` compares the function with other implementations. -/
  numeric : Bool := false
  obligations : List Obligation := []
  /-- A difference from another system that a user must know. -/
  note : String := ""

/-- What the export says about how the meaning was checked; the documentation of the head follows. -/
def SettledHead.text (s : SettledHead) : String :=
  let kind := if s.convention then "OSR's own convention: " else "Standard meaning, checked by this project against its source: "
  let numeric := if s.numeric then " Compared with mpmath and Wolfram Engine at random points, among them \
    points beside the branch cuts and large arguments (data/definition-checks.tsv)." else ""
  kind ++ s.source ++ numeric ++ (if s.note.isEmpty then "" else " " ++ s.note)

def SettledHead.assurance (s : SettledHead) : Assurance :=
  if s.obligations.isEmpty then .reviewed else .formallyRelated

private def extends_ (n : Lean.Name) (note : String := "") : Obligation :=
  { cmp := "(real/complex agreement)", theoremName := n, note := note }

private def prop (cmp : String) (n : Lean.Name) (note : String := "") : Obligation :=
  { cmp, theoremName := n, note }

/-- The settled heads. -/
def settledHeads : List SettledHead := [
  /- Functions defined by an integral -/
  { symbol := ⟨"rubi1", "Erf"⟩, source := "DLMF 7.2.1.", numeric := true,
    obligations := [prop "erf' z = 2/√π e^(-z²)" ``Heads.hasDerivAt_complexErf, extends_ ``Heads.complexErf_ofReal] },
  { symbol := ⟨"rubi1", "Erfc"⟩, source := "DLMF 7.2.2.", numeric := true,
    obligations := [prop "erfc' z = -2/√π e^(-z²)" ``Heads.hasDerivAt_complexErfc, extends_ ``Heads.complexErfc_ofReal] },
  { symbol := ⟨"rubi1", "Erfi"⟩, source := "Mathematica's Erfi, erf(i z)/i, with erf as in DLMF 7.2.1.", numeric := true,
    obligations := [prop "erfi z = -i erf(i z)" ``Heads.complexErfi_eq, extends_ ``Heads.complexErfi_ofReal] },
  { symbol := ⟨"rubi1", "FresnelS"⟩, source := "DLMF 7.2.8, with the factor π/2 in the integrand.", numeric := true,
    obligations := [prop "S' z = sin(π z²/2)" ``Heads.hasDerivAt_complexFresnelS, extends_ ``Heads.complexFresnelS_ofReal] },
  { symbol := ⟨"rubi1", "FresnelC"⟩, source := "DLMF 7.2.7, with the factor π/2 in the integrand.", numeric := true,
    obligations := [prop "C' z = cos(π z²/2)" ``Heads.hasDerivAt_complexFresnelC, extends_ ``Heads.complexFresnelC_ofReal] },
  { symbol := ⟨"rubi1", "SinIntegral"⟩, source := "DLMF 6.2.9.", numeric := true,
    obligations := [prop "Si' z = sin z / z" ``Heads.hasDerivAt_complexSinIntegral, extends_ ``Heads.complexSinIntegral_ofReal] },
  { symbol := ⟨"rubi1", "SinhIntegral"⟩, source := "DLMF 6.2.15.", numeric := true,
    obligations := [prop "Shi' z = sinh z / z" ``Heads.hasDerivAt_complexSinhIntegral, extends_ ``Heads.complexSinhIntegral_ofReal] },
  { symbol := ⟨"rubi1", "CosIntegral"⟩, source := "DLMF 6.2.13, the principal value; undefined on the cut (-∞, 0].", numeric := true,
    obligations := [prop "Ci' z = cos z / z" ``Heads.hasDerivAt_complexCosIntegral, extends_ ``Heads.complexCosIntegral_ofReal] },
  { symbol := ⟨"rubi1", "CoshIntegral"⟩, source := "DLMF 6.2.16, the principal value; undefined on the cut (-∞, 0].", numeric := true,
    obligations := [prop "Chi' z = cosh z / z" ``Heads.hasDerivAt_complexCoshIntegral, extends_ ``Heads.complexCoshIntegral_ofReal] },
  { symbol := ⟨"rubi1", "ExpIntegralEi"⟩, numeric := true,
    source := "DLMF 6.2.5 over ℝ (a principal value for x > 0); over ℂ Mathematica's ExpIntegralEi, undefined on the cut (-∞, 0].",
    note := "For x < 0 the real function has a value and the complex one, on its cut, has none.",
    obligations := [prop "Ei' z = e^z / z" ``Heads.hasDerivAt_complexExpIntegralEi,
      prop "Ei' x = e^x / x" ``Heads.hasDerivAt_realExpIntegralEi, extends_ ``Heads.complexExpIntegralEi_ofReal "for x > 0"] },
  { symbol := ⟨"rubi1", "LogIntegral"⟩, numeric := true,
    source := "DLMF 6.2.8, li x = Ei(ln x); over ℂ Mathematica's LogIntegral, undefined on the cut (-∞, 1].",
    note := "For 0 < x < 1 the real function has a value and the complex one, on its cut, has none.",
    obligations := [prop "li' z = 1 / ln z" ``Heads.hasDerivAt_complexLogIntegral,
      prop "li' x = 1 / ln x" ``Heads.hasDerivAt_realLogIntegral, extends_ ``Heads.complexLogIntegral_ofReal "for x > 1"] },
  /- The gamma function and its relatives -/
  { symbol := ⟨"hypergeo0", "gamma"⟩, numeric := true,
    source := "the OpenMath CD hypergeo0 (whose integral has the misprint e^(-z) for e^(-t)) and DLMF 5.2.1; the values are Mathlib's Gamma.",
    obligations := [prop "gamma(z) = int_0^infinity t^(z-1) e^(-t) dt" ``MappingEvidence.gamma_complex_cmp "for Re z > 0",
      prop "gamma(x) = int_0^infinity t^(x-1) e^(-t) dt" ``MappingEvidence.gamma_real_cmp "for x > 0",
      prop "gamma(z + 1) = z gamma(z)" ``Complex.Gamma_add_one "for z ≠ 0", extends_ ``Complex.Gamma_ofReal] },
  { symbol := ⟨"rubi1", "Gamma"⟩, source := "DLMF 8.2.2, the principal value; undefined on the cut (-∞, 0] unless a is a positive integer.", numeric := true,
    obligations := [extends_ ``Toolkit.complexIncompleteGamma_ofReal] },
  { symbol := ⟨"rubi1", "ExpIntegralE"⟩, source := "DLMF 8.19.1, the principal value.", numeric := true,
    obligations := [prop "E_n' z = -E_(n-1) z" ``Heads.hasDerivAt_complexExpIntegralE, extends_ ``Heads.complexExpIntegralE_ofReal] },
  { symbol := ⟨"rubi1", "LogGamma"⟩, numeric := true,
    source := "Mathematica's LogGamma, the integral of ψ (DLMF 5.2.2) from 1; undefined on the cut (-∞, 0].",
    note := "It is not log Γ(z), which has other cuts.",
    obligations := [prop "exp(LogGamma z) = Γ(z)" ``Heads.exp_complexLogGamma,
      prop "LogGamma x = ln Γ(x)" ``Heads.realLogGamma_eq "for x > 0", extends_ ``Heads.complexLogGamma_ofReal] },
  { symbol := ⟨"rubi1", "PolyGamma"⟩, numeric := true,
    source := "DLMF 5.2.2 and 5.15 for the orders 0, 1, 2, …; Mathematica's PolyGamma for the orders -1, -2, ….",
    obligations := [prop "d/dz PolyGamma[n, z] = PolyGamma[n + 1, z]" ``Toolkit.hasDerivAt_complexPolyGamma,
      extends_ ``Toolkit.complexPolyGamma_ofReal] },
  { symbol := ⟨"rubi1", "Zeta"⟩, source := "DLMF 25.11.1 for Re s > 1, and its continuation in s; for Re a > 0 only.", numeric := true,
    obligations := [prop "ζ(s, 1) = ζ(s)" ``Toolkit.hurwitz_one "for s ≠ 1", extends_ ``Toolkit.hurwitz_ofReal] },
  /- Series -/
  { symbol := ⟨"rubi1", "BesselJ"⟩, source := "DLMF 10.2.2, the principal value; the values are Mathlib's besselJ.", numeric := true,
    obligations := [extends_ ``Toolkit.besselJ_ofReal] },
  { symbol := ⟨"rubi1", "PolyLog"⟩, source := "DLMF 25.12.10 for |z| < 1, and its continuation; undefined on the cut [1, ∞).", numeric := true,
    obligations := [prop "Li_s z = Σ z^n / n^s" ``Heads.hasSum_complexPolyLog "for |z| < 1",
      prop "z Li_s' z = Li_(s-1) z" ``Heads.hasDerivAt_complexPolyLog, extends_ ``Heads.complexPolyLog_ofReal] },
  { symbol := ⟨"osr1", "re_polylog"⟩, domains := [.real], convention := true, numeric := true,
    source := "a symbol of OSR, the real part of the principal polylogarithm for a real argument, also on the cut, where both limits have the same real part.",
    obligations := [prop "limit of Re Li_2" ``Toolkit.tendsto_re_complexPolyLog_two, prop "limit of Re Li_3" ``Toolkit.tendsto_re_complexPolyLog_three,
      prop "limit of Re Li_4" ``Toolkit.tendsto_re_complexPolyLog_four] },
  { symbol := ⟨"rubi1", "ProductLog"⟩, source := "DLMF 4.13.1, the principal branch; undefined on the cut (-∞, -1/e].", numeric := true,
    obligations := [prop "W e^W = z" ``Heads.complexProductLog_mul_exp, prop "W(y e^y) = y" ``Heads.realProductLog_eq "for real y > -1",
      extends_ ``Heads.complexProductLog_ofReal] },
  { symbol := ⟨"rubi1", "Hypergeometric2F1"⟩, source := "DLMF 15.2.1, the principal branch, for c = b + 1 or c = a + 1 only; undefined on the cut [1, ∞).", numeric := true,
    obligations := [prop "the sum of the hypergeometric series" ``Toolkit.hypergeometric2F1_eq "for |z| < 1",
      extends_ ``Toolkit.hypergeometric2F1_ofReal] },
  { symbol := ⟨"rubi1", "HypergeometricPFQ"⟩, source := "DLMF 16.2.1, for p ≤ q, and for the one form of ₃F₂ that RUBI uses, undefined on its cut [1, ∞).", numeric := true,
    obligations := [prop "the sum of the series of ₃F₂" ``Toolkit.hypergeometric3F2_hasSum "for |z| < 1",
      extends_ ``Toolkit.hypergeometricPFQ_ofReal, extends_ ``Toolkit.hypergeometric3F2_ofReal] },
  { symbol := ⟨"rubi1", "AppellF1"⟩, source := "DLMF 16.13.1 and 16.15.1, for c = a + 1 only; undefined for x or y on the cut [1, ∞).", numeric := true,
    obligations := [prop "F₁(a; b, 0; a + 1; x, y) = ₂F₁(b, a; a + 1; x)" ``Toolkit.appellF1_zero, extends_ ``Toolkit.appellF1_ofReal] },
  /- Elliptic integrals -/
  { symbol := ⟨"rubi1", "EllipticF"⟩, source := "DLMF 19.2.4, with m = k².", numeric := true,
    obligations := [prop "dF/dφ = 1/√(1 - m sin² φ)" ``Heads.hasDerivAt_complexEllipticF, extends_ ``Heads.complexEllipticF_ofReal] },
  { symbol := ⟨"rubi1", "EllipticE"⟩, source := "DLMF 19.2.5, with m = k².", numeric := true,
    obligations := [prop "dE/dφ = √(1 - m sin² φ)" ``Heads.hasDerivAt_complexEllipticE, extends_ ``Heads.complexEllipticE_ofReal] },
  { symbol := ⟨"rubi1", "EllipticPi"⟩, domains := [.real], numeric := true,
    source := "DLMF 19.2.7, with n = α² and m = k²; for n > 1 the Cauchy principal value, by the change of characteristic of DLMF 19.7.8.",
    note := "That the formula for n > 1 is the principal value is not proved in Lean.",
    obligations := [prop "dΠ/dφ = 1/((1 - n sin² φ) √(1 - m sin² φ))" ``Heads.hasDerivAt_realEllipticPi] },
  /- Sums and derivatives -/
  { symbol := ⟨"arith1", "sum"⟩, source := "the OpenMath CDs arith1 and interval1: sum(integer_interval(a, b), λk. u) is the sum of u over the integers k with a ≤ k ≤ b; 0 if there is none.",
    note := "a must be an integer and b a rational number; u must have a value at each of these k.",
    obligations := [prop "n in integer_interval(a, b) iff n in Z, a ≤ n, and n ≤ b" ``MappingEvidence.sumRange_spec,
      prop "the sum over integer_interval(m, n)" ``MappingEvidence.finiteSum_spec] },
  { symbol := ⟨"calculus1", "diff"⟩, source := "the OpenMath CD calculus1: diff(λx. u)(t) is the derivative of u at t, where u is defined near t and differentiable at t.",
    obligations := [prop "diff(f)(t) = f'(t)" ``MappingEvidence.derivative_spec,
      prop "diff(lambda y:a(y) + b(y))(x) = diff(lambda y:a(y))(x) + diff(lambda y:b(y))(x)" ``MappingEvidence.derivative_cmp1,
      prop "diff(lambda y:a(y) * b(y))(x) = diff(lambda y:a(y))(x) * b(x) + a(x) * diff(lambda y:b(y))(x)" ``MappingEvidence.derivative_cmp2] },
  /- Constants and numbers -/
  { symbol := ⟨"nums1", "gamma"⟩, source := "the OpenMath CD nums1 and DLMF 5.2.3; Mathlib's eulerMascheroniConstant.",
    obligations := [prop "gamma = limit_(m -> infinity)(sum_(j ranges from 1 to m)(1/j) - ln m)" ``MappingEvidence.eulerGamma_cmp] },
  { symbol := ⟨"nums1", "i"⟩, domains := [.complex], source := "the OpenMath CD nums1, the square root of -1; Mathlib's Complex.I.",
    obligations := [prop "i^2 = -1" ``Complex.I_sq] },
  { symbol := ⟨"combinat1", "binomial"⟩, source := "the OpenMath CD combinat1; for natural numbers only.",
    obligations := [prop "binomial(n,m) = n!/(m!*(n-m)!)" ``MappingEvidence.binomial_cmp "for m ≤ n"] },
  { symbol := ⟨"rubi1", "Numerator"⟩, source := "the numerator of a rational number in lowest terms with a positive denominator; undefined where the value is not rational.",
    obligations := [prop "the numerator of p/q is p, for coprime p and q > 0" ``MappingEvidence.numerator_denominator] },
  { symbol := ⟨"rubi1", "Denominator"⟩, source := "the positive denominator of a rational number in lowest terms; undefined where the value is not rational.",
    obligations := [prop "the denominator of p/q is q, for coprime p and q > 0" ``MappingEvidence.numerator_denominator] },
  { symbol := ⟨"rubi1", "IntPart"⟩, domains := [.real], source := "Mathematica's IntegerPart, rounding toward 0.",
    obligations := [prop "|v - IntPart v| < 1, with the sign of v" ``MappingEvidence.intPart_spec] },
  { symbol := ⟨"rubi1", "FracPart"⟩, domains := [.real], source := "Mathematica's FractionalPart, v - IntPart v.",
    obligations := [prop "|FracPart v| < 1, with the sign of v" ``MappingEvidence.intPart_spec] },
  /- Polynomials -/
  { symbol := ⟨"rubi1", "PolyQ"⟩, convention := true,
    source := "PolyQ(P) says that the values of P are those of a polynomial. RUBI's test looks at the form of P, and every expression that passes it has this property." },
  { symbol := ⟨"rubi1", "Coeff"⟩, source := "the coefficient of x^k of the polynomial that has the values of P.",
    obligations := [prop "P(v) = Σ Coeff(P, k) v^k, k ≤ Expon(P)" ``MappingEvidence.coeff_expon] },
  { symbol := ⟨"rubi1", "Expon"⟩, source := "the degree of the polynomial that has the values of P; undefined for the zero polynomial.",
    obligations := [prop "Coeff(P, Expon(P)) ≠ 0, and the later coefficients are 0" ``MappingEvidence.expon_coeff_ne_zero] },
  { symbol := ⟨"rubi1", "PolynomialQuotient"⟩, source := "the quotient of the division of polynomials with remainder; undefined for the divisor 0.",
    obligations := [prop "P = Q PolynomialQuotient(P, Q) + PolynomialRemainder(P, Q)" ``MappingEvidence.quotient_remainder,
      prop "the remainder has a smaller degree than Q" ``MappingEvidence.remainder_degree] },
  { symbol := ⟨"rubi1", "PolynomialRemainder"⟩, source := "the remainder of the division of polynomials; undefined for the divisor 0.",
    obligations := [prop "P = Q PolynomialQuotient(P, Q) + PolynomialRemainder(P, Q)" ``MappingEvidence.quotient_remainder,
      prop "the remainder has a smaller degree than Q" ``MappingEvidence.remainder_degree] },
  /- Conditions on functions: symbols of OSR -/
  { symbol := ⟨"osr1", "identity"⟩, convention := true, source := "two functions are defined everywhere and equal." },
  { symbol := ⟨"osr1", "constant"⟩, convention := true, source := "a function is defined everywhere and has one value." },
  { symbol := ⟨"osr1", "agree"⟩, convention := true, source := "two functions are equal at every point where both are defined. It holds of two functions that are nowhere defined together." },
  { symbol := ⟨"osr1", "differentiable"⟩, convention := true, source := "a function is differentiable at every point near which it is defined." },
  { symbol := ⟨"osr1", "piecewiseLinear"⟩, convention := true, source := "one constant other than 0 is the derivative of a function at every point near which it is defined." },
  { symbol := ⟨"osr1", "nonconstant"⟩, convention := true, source := "a function is constant near no point near which it is defined.",
    obligations := [prop "x has this property" ``MappingEvidence.nonconstant_id] },
  { symbol := ⟨"osr1", "defined_near"⟩, convention := true, source := "for a function u of y and a function y of x: at every point near which u(y(x)) is defined, u is defined near the value of y.",
    obligations := [prop "every u that is defined everywhere has this property" ``MappingEvidence.definedNear_total] },
  { symbol := ⟨"osr1", "open_domain"⟩, convention := true, source := "a function is defined near every point where it is defined.",
    obligations := [prop "it implies osr1#defined_near for every y" ``MappingEvidence.openDomain_definedNear] },
  { symbol := ⟨"osr1", "apart"⟩, convention := true, source := "two functions differ at every point where both are defined." },
  { symbol := ⟨"osr1", "above"⟩, convention := true, source := "the difference of two functions is a positive real number at every point where both are defined." }]

/-- The evidence for a head in a domain, if its meaning is settled there. -/
def settled? (s : OMSymbol) (d : Domain) : Option SettledHead :=
  settledHeads.find? fun h => h.symbol == s && h.domains.contains d

/-- The heads whose meaning is not settled: the domains, and the open question. -/
def openQuestions : List (OMSymbol × List Domain × String) := [
  (⟨"arith1", "gcd"⟩, [.real, .complex], "The CD says that a gcd is positive, but gcd(0, 0) is 0 here. No proved rule uses it."),
  (⟨"rubi1", "Atan2"⟩, [.real, .complex], "Over ℂ the function has a value on its branch cuts, where conventions differ. \
    Should it be undefined there, as the other functions are, or keep the value? The two domains must stay in step."),
  (⟨"rubi1", "EllipticPi"⟩, [.complex], "Which value should it have for a real n > 1 and |Re φ| > π/2, where the path passes a pole on the \
    real axis? OSR takes the principal value there, the mean of the values for n + i0 and n - i0, so that the function extends the real one; mpmath takes one of the \
    two, and Mathematica one of the three. At all other points OSR's function is the integral in t = sin θ along the segment from 0 to sin φ (the second form of DLMF 19.2.7), \
    as Carlson's form (DLMF 19.25.14) and mpmath have it. Two other functions differ from it at some of these other points: DLMF's first form, the integral in θ along the \
    segment from 0 to φ, and Mathematica's EllipticPi, by the residue π √n / √((1 - n) (n - m)): for example at (n, φ, m) = (1.29, 1.5 + 0.4 i, -1.89) \
    and (-2.79, 0.54 + 0.99 i, 0.18 - 2.4 i). (The documentation gives (2.75, 1.30 - 0.55 i, 1.97 + 2.28 i) as such a point; that is wrong, the two agree there.)")]

/-- The open questions about a head in a domain. -/
def unresolved (s : OMSymbol) (d : Domain) : List String :=
  openQuestions.filterMap fun (t, ds, q) => if t == s && ds.contains d then some q else none

end OSRExport
