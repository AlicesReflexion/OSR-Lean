# Shared lemmas

<!-- Written by scripts/lemma_index.py from the comments at the top of the files; do not edit. -->

Where to look before you write a lemma, and where to put a new one: general lemmas go in a small file of
`OSR/Toolkit` named by its subject, lemmas for one section in its `Lemmas` files, and lemmas about the
statement of a rule in the `RuleLemmas` file of its section ([core v2](core-v2.md), section 8).

## General lemmas

| File | About |
|---|---|
| [`AbsoluteFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AbsoluteFactors.lean) | A factor that is constant near each point, with absolute values. |
| [`AddedTerm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AddedTerm.lean) | A rule for `0 D + F` gives one for `F`: the term `D` carries what a cut leaves out. |
| [`AffineSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AffineSubstitution.lean) | The substitution `y = a + b x`. |
| [`Algebraic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Algebraic.lean) | Powers of sums, products, and conjugates. |
| [`AmplitudeIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AmplitudeIntegral.lean) | Integrals in an amplitude. |
| [`AppellF1.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AppellF1.lean) | Appell's `F₁(a; b₁, b₂; a + 1; x, y)`. |
| [`AppellF1Calc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/AppellF1Calc.lean) | `AppellF1` in rule proofs. |
| [`ArccothExponential.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArccothExponential.lean) | The exponential of a multiple of arccoth w. |
| [`ArctanByParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanByParts.lean) | Integration by parts with `arctan (c + d T(x))`, where `T` is `tan`, `cot`, `tanh`, or `coth`. |
| [`ArctanHalf.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanHalf.lean) | `arctan (v ± √(v² + 1))` over ℂ. |
| [`ArctanLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanLinear.lean) | `(a + b arctan(c x))^n/(d + e x)` over ℂ. |
| [`ArctanLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanLogarithm.lean) | The arctangent as two logarithms, over ℂ. |
| [`ArctanPolyLog.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanPolyLog.lean) | `(a + b arctan(c x))^p Li_s(u)` over ℂ. |
| [`ArctanPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanPowers.lean) | The arctangent of `c x^n` and of `1/(c x^n)`. |
| [`ArctanSum.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanSum.lean) | `arctan(z) + arctan(1/z)` is `π/2` or `-π/2`. |
| [`ArctanhByParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanhByParts.lean) | Integration by parts with `arctanh (c + d T(x))`, where `T` is `tan`, `cot`, `tanh`, or `coth`. |
| [`ArctanhLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ArctanhLogarithm.lean) | The inverse hyperbolic tangent over `ℝ` as a difference of logarithms. |
| [`BasePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BasePowers.lean) | Powers of a base that changes sign. |
| [`BesselJ.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BesselJ.lean) | Derivatives of the Bessel function `J`. |
| [`BinomialFractionGoals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialFractionGoals.lean) | Rules whose result is a term and a finite sum. |
| [`BinomialFractionResults.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialFractionResults.lean) | `x^j / (a + b x^n)` as RUBI writes its partial fractions. |
| [`BinomialFractionSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialFractionSums.lean) | Partial fractions of `x^j / (a + b x^n)` with constants `r` and `s`. |
| [`BinomialPartialFractions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialPartialFractions.lean) | Partial fractions of `x^m / (a + b x^n)` with cosines. |
| [`BinomialProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BinomialProducts.lean) | Products of powers of `a + b x^n`: recurrences, proportional factors, and corrected rules. |
| [`BracketMoves.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BracketMoves.lean) | Rules that only move brackets. |
| [`BranchCutBody.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutBody.lean) | Rules whose proof uses that the listed expressions are off their cuts. |
| [`BranchCutConstants.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutConstants.lean) | Branch cuts of arctangents without a condition on the coefficient. |
| [`BranchCutDirect.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutDirect.lean) | Rules with a branch cut where the integrand has other logarithms. |
| [`BranchCutLogarithm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutLogarithm.lean) | Logarithms and arctangents off their branch cuts. |
| [`BranchCutOpenMap.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutOpenMap.lean) | The logarithm of a function that maps neighborhoods onto neighborhoods jumps where the function meets the branch cut. |
| [`BranchCutPoints.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutPoints.lean) | Rules that leave out a branch cut and isolated points. |
| [`BranchCutPolyLog.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutPolyLog.lean) | Polylogarithms off the branch cut of the logarithm. |
| [`BranchCutResult.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutResult.lean) | Rules that leave out a branch cut of the result only. |
| [`BranchCutShapes.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutShapes.lean) | Expressions that vary, by a check on their shape. |
| [`BranchCutSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCutSubstitution.lean) | Substitution rules off their branch cuts. |
| [`BranchCuts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/BranchCuts.lean) | Rules that leave out branch cuts. |
| [`CarriedIntegrand.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CarriedIntegrand.lean) | Integrands carried through a substitution. |
| [`ComplexSquareRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ComplexSquareRoots.lean) | The complex square root at nonnegative real numbers and at small literals. |
| [`ConjugatePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConjugatePowers.lean) | Exponentials of `arctan(w)` and `arctanh(w)` as powers of two conjugate factors. |
| [`ConjugateQuotient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConjugateQuotient.lean) | Quotients of two conjugate factors. |
| [`ConstantAngle.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConstantAngle.lean) | Radicands with a constant angle. |
| [`ConstantFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ConstantFactor.lean) | A factor with one value in front of an integral. |
| [`CosecantReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CosecantReduction.lean) | Reduction formulas with `a + b csc (e + f x)`. |
| [`CubeRootSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CubeRootSubstitution.lean) | A logarithm and two integrals at a cube root. |
| [`CutResultLaws.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CutResultLaws.lean) | Rules whose result has a logarithm that the integrand does not have. |
| [`CutResultSeveral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CutResultSeveral.lean) | Rules over ℂ with several integrals in the result, off branch cuts. |
| [`CutThinQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/CutThinQuadratic.lean) | The branch cut of `ln (f + g x²)` and `ln (f + g x)`. |
| [`DefinedCondition.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/DefinedCondition.lean) | Linear combinations of integrals, with conditions that a value exists. |
| [`DenominatorOf.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/DenominatorOf.lean) | Substitutions with the denominator of an expression. |
| [`DerivedSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/DerivedSubstitution.lean) | Substitutions with a computed derivative. |
| [`ElementaryDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ElementaryDerivatives.lean) | Derivatives of `a + b x`, `a + b x²`, and of `exp`, `sin`, `cos`, and `ln` of a function, for both domains; where a power is defined near a point; the tactic `deriv_sum` for a sum of products. |
| [`Elliptic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Elliptic.lean) | Lemmas for the rules with `EllipticF` and `EllipticE`. |
| [`EllipticArc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticArc.lean) | `EllipticF` and `EllipticE` at the amplitudes `arcsin (w x)` and `arctan (w x)`. |
| [`EllipticCubic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticCubic.lean) | Elliptic integrals of a cubic `f = a + b x³`, over ℝ and ℂ. |
| [`EllipticPi.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPi.lean) | `EllipticPi` in proofs of rules, over ℝ. |
| [`EllipticPiComplex.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiComplex.lean) | `EllipticPi` in proofs of rules, over ℂ. |
| [`EllipticPiFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiFactor.lean) | Rules whose result is `K Π(n; arcsin w \| m)` with `w²` a quotient of linear functions of `k`. |
| [`EllipticPiLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiLinear.lean) | Rules with `EllipticPi` and three roots of polynomials, over ℂ. |
| [`EllipticPiQuartic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiQuartic.lean) | Rules with `EllipticPi` and the root of a quartic, over ℂ. |
| [`EllipticPiReal.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticPiReal.lean) | Sums of an arctangent and an elliptic integral of the third kind, over ℝ. |
| [`EllipticRatio.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticRatio.lean) | The amplitude `arcsin √((c + d)(a + b k)/((a + b)(c + d k)))`, over ℝ. |
| [`EllipticReal.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticReal.lean) | Elliptic integrals over ℝ at a differentiable amplitude. |
| [`EllipticRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EllipticRoot.lean) | The square roots in elliptic integrands. |
| [`EntireHypergeometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EntireHypergeometric.lean) | The entire generalized hypergeometric functions. |
| [`ErrorFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ErrorFunctions.lean) | Error functions, for both domains. |
| [`ErrorIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ErrorIntegrals.lean) | Laws of the error functions and the Fresnel integrals, for both domains. |
| [`EulerSubstitutions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EulerSubstitutions.lean) | The square root of a quadratic polynomial, for Euler's substitutions. |
| [`EvenPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/EvenPower.lean) | A real power that is positive. |
| [`ExcludedArguments.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExcludedArguments.lean) | Integral functions of an argument that is not zero. |
| [`ExcludedPoints.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExcludedPoints.lean) | Rules that leave out points. |
| [`Exponential.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Exponential.lean) | Exponentials of linear and quadratic functions, and nested powers. |
| [`ExponentialArctanh.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialArctanh.lean) | `arctanh(a x)` and `arctanh(1/(a x))` have the derivative `a c/(c + d x²)` for `d = -a² c`. |
| [`ExponentialBase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialBase.lean) | Exponentials `F^(q x)` whose exponent is not constant. |
| [`ExponentialForm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialForm.lean) | Sine and cosine as rational functions of one exponential. |
| [`ExponentialInverseHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialInverseHyperbolic.lean) | The exponential of `arccosh u` and `arcsinh u`. |
| [`ExponentialPowerQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialPowerQuadratic.lean) | Products `(α + β x) (c + d x²)ᵖ exp(n Y)`, where `Y' = k/(c + d x²)`. |
| [`ExponentialRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialRoot.lean) | The substitution `y = F ^ (e (c + d x) / k)`. |
| [`ExponentialRules.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ExponentialRules.lean) | Rules for `F ^ q(x)`, with and without a substitution. |
| [`FactorReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FactorReduction.lean) | A factor with derivative zero in front of an integral. |
| [`FactorSlope.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FactorSlope.lean) | Locally constant factors of unknown functions. |
| [`FractionalRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FractionalRoots.lean) | Substitutions with cube and fourth roots. |
| [`FreeFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/FreeFactor.lean) | Rules with a free factor `ff[e, f]`, over ℝ. |
| [`General.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/General.lean) | Lemmas used by several chapters: domains, derivatives, changes of variable, and integrand rewrites. |
| [`GeneralRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/GeneralRoot.lean) | The substitution `y = u ^ (1/k)` for any base `u`. |
| [`HalfAngles.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfAngles.lean) | Half angles of `arccosh`, `arccos`, and `arcsin` of `c + d x²` with `c = ±1`. |
| [`HalfAnglesImaginary.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfAnglesImaginary.lean) | Half angles of `arcsinh (c + d x²)` with `c² = -1`. |
| [`HalfPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfPower.lean) | The power `x ^ (n/2)` beside `x ^ n`. |
| [`HalfShift.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HalfShift.lean) | The exponents m and m + 1/2. |
| [`HeadFree.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HeadFree.lean) | Rules without heads, over ℝ with an open part. |
| [`HurwitzZeta.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HurwitzZeta.lean) | The Hurwitz zeta function `ζ(s, a)` for `Re a > 0`. |
| [`Hyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hyperbolic.lean) | Derivatives of the hyperbolic functions. |
| [`HyperbolicSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HyperbolicSine.lean) | Reductions for powers of hyperbolic sine and cosine, and corrected rules. |
| [`Hypergeometric2F1.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1.lean) | `₂F₁(a, b; b + 1; z)`, continued to the plane cut along `[1, ∞)`. |
| [`Hypergeometric2F1Calc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1Calc.lean) | `Hypergeometric2F1` in rule proofs. |
| [`Hypergeometric2F1Exp.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1Exp.lean) | Exponentials times `₂F₁` for a negative integer exponent. |
| [`Hypergeometric2F1Range.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1Range.lean) | `₂F₁` for a binomial, where the exponent may be a natural number. |
| [`Hypergeometric2F1Real.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric2F1Real.lean) | `₂F₁` in RUBI's results over ℝ. |
| [`Hypergeometric3F2.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric3F2.lean) | `₃F₂(1, s, s; s + 1/2, s + 1; z)`, continued to the plane cut along `[1, ∞)`. |
| [`Hypergeometric3F2Calc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Hypergeometric3F2Calc.lean) | `₃F₂(1, s, s; s + 1/2, s + 1; z)` in rules, over ℝ and ℂ. |
| [`HypergeometricIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HypergeometricIntegrals.lean) | The entire `pFq` functions in RUBI's integrals. |
| [`HypergeometricPFQ.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/HypergeometricPFQ.lean) | `pFq(a; b; z)` with at most as many upper as lower parameters. |
| [`ImaginaryVariable.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ImaginaryVariable.lean) | Rules with the imaginary unit. |
| [`IncompleteGamma.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IncompleteGamma.lean) | The upper incomplete gamma function. |
| [`IncompleteGammaPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IncompleteGammaPowers.lean) | The incomplete gamma function `Γ(s, w)` times a power of `w`: where it is defined, and `gammaPow_deriv`, the derivative of `N(x) w(x)^(-s) Γ(s, w(x))` for `N` proportional to `w^s`. |
| [`IncompleteGammaSeries.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IncompleteGammaSeries.lean) | The upper incomplete gamma function as a series. |
| [`IntegerExponents.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerExponents.lean) | From fractional powers to integer exponents. |
| [`IntegerLiterals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerLiterals.lean) | Integer literals read as integers. |
| [`IntegerPowerProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerPowerProducts.lean) | Integer powers of a product: moving a factor out of the power, and canceling it. |
| [`IntegerPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegerPowers.lean) | Integer powers at a base that may be zero: shifts of the exponent on the domain of both sides. |
| [`IntegralFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralFunctions.lean) | Lemmas for the rules with `Si`, `Ci`, `Shi`, `Chi`, and `Ei`. |
| [`IntegralFunctionsAffine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/IntegralFunctionsAffine.lean) | `Si`, `Ci`, `Shi`, `Chi`, and `Ei` at an affine argument. |
| [`InverseFunctionPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseFunctionPowers.lean) | Powers in rules with an inverse function over ℝ. |
| [`InverseHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolic.lean) | Inverse hyperbolic functions over ℝ: definitions as logarithms, and derivatives. |
| [`InverseHyperbolicCosine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicCosine.lean) | Inverse hyperbolic cosine: domains, derivatives, and corrected rules. |
| [`InverseHyperbolicSamples.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSamples.lean) | Sample values for the rules with inverse hyperbolic sine and cosine, and what it means that a rule applies there. |
| [`InverseHyperbolicSecant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSecant.lean) | Substitution by `arccosh(1/u(x))` and `arcsinh(1/u(x))`. |
| [`InverseHyperbolicSecantFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSecantFunctions.lean) | The inverse hyperbolic secant and cosecant of a function. |
| [`InverseHyperbolicSecantParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSecantParts.lean) | Integration by parts with `arccosh(1/w)`. |
| [`InverseHyperbolicSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicSine.lean) | Inverse hyperbolic sine: derivatives, and corrected rules. |
| [`InverseHyperbolicTangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseHyperbolicTangent.lean) | Inverse hyperbolic tangent and cotangent: exponentials, derivatives, and corrected rules. |
| [`InverseSecantFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSecantFunctions.lean) | The inverse secant and cosecant of a function. |
| [`InverseSecantSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSecantSubstitution.lean) | Substitution by `arccos(1/u(x))` and `arcsin(1/u(x))`. |
| [`InverseSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSine.lean) | Inverse sine and cosine: domains, and corrected rules. |
| [`InverseSineFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseSineFunctions.lean) | The inverse sine and cosine of a function over ℝ. |
| [`InverseTangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTangent.lean) | Inverse tangent and cotangent, also of hyperbolic functions, and corrected rules. |
| [`InverseTangentHalfPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTangentHalfPowers.lean) | Powers of `cos y` for `y = arctan w`. |
| [`InverseTangentSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTangentSubstitution.lean) | One integral at `arctan w` or `arctanh w`. |
| [`InverseTangentValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTangentValues.lean) | The sine and cosine of an inverse tangent. |
| [`InverseTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/InverseTrigonometric.lean) | Inverse sine and cosine over ℝ as other inverse functions. |
| [`JumpNoAntiderivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/JumpNoAntiderivative.lean) | No antiderivative near a jump. |
| [`LawsWithHeads.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LawsWithHeads.lean) | The laws of logarithms, powers, and inverse functions in an interpretation with heads. (Those of `PowerCalc` are in `OSR/FractionalPower/WithExt.lean`.) |
| [`LinearCombination.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombination.lean) | Results that are linear combinations of integrals. |
| [`LinearCombinationArctan.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationArctan.lean) | Linear combinations of integrals: half of an arctangent. |
| [`LinearCombinationFunctions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationFunctions.lean) | Linear combinations of integrals: hyperbolic functions, exponentials, and logarithms. |
| [`LinearCombinationHalves.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationHalves.lean) | Powers with half the exponent, and factors of binomials. |
| [`LinearCombinationNear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationNear.lean) | Linear combinations of integrals: isolated zeros. |
| [`LinearCombinationPolynomials.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationPolynomials.lean) | Linear combinations of integrals: polynomial heads. |
| [`LinearCombinationPowerFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationPowerFactor.lean) | Linear combinations of integrals: a power taken out of a sum. |
| [`LinearCombinationRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationRoots.lean) | Linear combinations of integrals: constant roots and powers. |
| [`LinearCombinationSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LinearCombinationSums.lean) | Linear combinations of integrals: sums over coefficients. |
| [`LiteralSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LiteralSubstitution.lean) | Rules whose integrand is literally `H[g(x)]`. |
| [`LocalFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocalFactor.lean) | Substitutions with a factor that is constant only near each point. |
| [`LocallyConstantBases.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantBases.lean) | Locally constant factors with several new bases. |
| [`LocallyConstantExcluded.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantExcluded.lean) | A locally constant factor, away from the zeros of a new denominator. |
| [`LocallyConstantFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantFactor.lean) | Locally constant factors: rules `∫ F = C(x) ∫ H`. |
| [`LocallyConstantMonomials.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantMonomials.lean) | Powers of `x` with sums of exponents. |
| [`LocallyConstantOffCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantOffCut.lean) | Locally constant factors off a branch cut. |
| [`LocallyConstantPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantPowers.lean) | Locally constant products of powers, from the logarithmic derivatives of the bases. |
| [`LocallyConstantQuotients.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantQuotients.lean) | A power of a square or a product, divided by the powers of its factors. |
| [`LocallyConstantRatios.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantRatios.lean) | A power divided by the power of a constant multiple of its base. |
| [`LocallyConstantScale.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantScale.lean) | Locally constant factors: a constant taken out of a base. |
| [`LocallyConstantSlope.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantSlope.lean) | The logarithmic derivative of a product of powers, as an expression. |
| [`LocallyConstantSquares.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantSquares.lean) | Factors of perfect squares and of products. |
| [`LocallyConstantSum.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantSum.lean) | Results that are a sum of integrals with locally constant factors. |
| [`LocallyConstantSums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantSums.lean) | A sum of a sine and a cosine is not constant near any point. |
| [`LocallyConstantTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LocallyConstantTrigonometric.lean) | Trigonometric bases vary. |
| [`LogAbs.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogAbs.lean) | `ln\|v\|` over ℝ. |
| [`LogIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogIntegral.lean) | Lemmas for the rules with `LogIntegral`. |
| [`LogarithmDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmDerivatives.lean) | Derivatives over ℝ of `ln \|u\|` for the rules with inverse functions. |
| [`LogarithmFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmFactor.lean) | Factors of the argument of a logarithm. |
| [`LogarithmLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmLinear.lean) | Integration by parts with the logarithm of a linear function. |
| [`LogarithmOverRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmOverRoot.lean) | `1/(ψ (a + b W))` for `W' = w/φ`, where `φ/ψ` is locally constant. |
| [`LogarithmParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmParts.lean) | Integration by parts with a logarithm. |
| [`LogarithmProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmProducts.lean) | Products with logarithms of linear and quadratic functions, and corrected rules. |
| [`LogarithmRatios.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmRatios.lean) | Logarithms of products and quotients of powers of `a + b x` and `c + d x`. |
| [`LogarithmSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmSubstitution.lean) | The substitution `y = ln(c x ^ n)`. |
| [`LogarithmWeights.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmWeights.lean) | The substitution `y = ln(c x ^ n)` with a locally constant factor. |
| [`Logarithmic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Logarithmic.lean) | Splitting logarithms, and constant factors of their arguments. |
| [`LogarithmicDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/LogarithmicDerivative.lean) | Locally constant products of powers. |
| [`MathlibImports.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MathlibImports.lean) | The Mathlib modules proofs and lemmas import (see scripts/rename_v2/apply.py). |
| [`MiscellaneousAlgebraic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MiscellaneousAlgebraic.lean) | Small identities for powers and quotients, and the sign of a cubic under a root. |
| [`MiscellaneousHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MiscellaneousHyperbolic.lean) | Weights with powers and logarithms of hyperbolic functions, and corrected rules. |
| [`MiscellaneousTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MiscellaneousTrigonometric.lean) | Integer frequencies, exponential forms of trigonometric functions, and corrected rules. |
| [`MonomialCarry.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialCarry.lean) | Integrands whose parts are monomials in two functions. |
| [`MonomialPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/MonomialPower.lean) | Powers of products over ℝ. |
| [`NestedAbsolutePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NestedAbsolutePowers.lean) | Powers of powers, with absolute values. |
| [`NoCommonDomain.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NoCommonDomain.lean) | Rules whose two sides never both have a real value. |
| [`NoInstance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NoInstance.lean) | Rules with no instance over ℝ. |
| [`NoInstanceVariant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NoInstanceVariant.lean) | Variants of rules with no instance. |
| [`Nonconstant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Nonconstant.lean) | Functions that are not constant near any point. |
| [`NonzeroFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/NonzeroFactors.lean) | Factors that are not zero by the conditions of a rule. |
| [`OffCutThin.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OffCutThin.lean) | Exclusions over ℝ that contain no interval. |
| [`OffCutWeights.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OffCutWeights.lean) | Rules with a weight, off the branch cut over ℂ. |
| [`OffLogLaws.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OffLogLaws.lean) | What the generic proofs use, in `offLog`. |
| [`OpenSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OpenSubstitution.lean) | Substitutions at a point where the derivative of the inner function is zero. |
| [`OppositeArguments.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OppositeArguments.lean) | Powers of products over ℂ, by the signs of the imaginary parts. |
| [`OppositeFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OppositeFactors.lean) | Two linear factors in the sine whose product is a multiple of the squared cosine. |
| [`OppositeRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/OppositeRoots.lean) | `√u √v = √(u v)` for `u = r + g x` and `v = s - (s g/r) x` with `r, s > 0`. |
| [`PerfectSquarePower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PerfectSquarePower.lean) | An integer power of a quadratic with discriminant `0`: if `b ^ 2 = 4 a c` and `c ≠ 0`, then `(a + b x + c x ^ 2) ^ k = c ^ (-k) (b / 2 + c x) ^ (2 k)`. |
| [`Phase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Phase.lean) | `x cos u + y sin u` as one cosine. |
| [`PiecewiseLinear.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PiecewiseLinear.lean) | Rules for piecewise linear functions. |
| [`PiecewiseLinearIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PiecewiseLinearIntegrals.lean) | Rules for piecewise linear functions with two integrals, and powers of a function. |
| [`PiecewiseLinearRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PiecewiseLinearRoots.lean) | Roots of two piecewise linear functions. |
| [`PolyGamma.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolyGamma.lean) | The logarithmic gamma function and the polygamma functions of integer order. |
| [`PolyLog.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolyLog.lean) | Lemmas for the rules with `PolyLog`. |
| [`PolyLogArcs.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolyLogArcs.lean) | Polylogarithms of a function of `x`. |
| [`PolyLogArctanh.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PolyLogArctanh.lean) | Powers of `a + b arctanh (c x)` over `d + e x`. |
| [`PositiveFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PositiveFactor.lean) | A constant factor inside a power. |
| [`PowerBase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerBase.lean) | The base of a power with a nonconstant exponent. |
| [`PowerIdentities.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerIdentities.lean) | Identities of powers with principal values. |
| [`PowerSplit.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerSplit.lean) | Powers of products: a positive factor, and `1 - z ^ 2`. |
| [`PowerSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerSubstitution.lean) | Reciprocal substitutions, square roots of powers, and integer multiples in exponentials. |
| [`PowerSuccSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerSuccSubstitution.lean) | The substitution `y = x ^ (m + 1)`. |
| [`PowerWeight.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowerWeight.lean) | Substitutions `y = c x ^ n` and `y = ln (c x ^ n)`. |
| [`PowersOfSquares.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/PowersOfSquares.lean) | Integer powers of products of squares. |
| [`ProductsOfRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ProductsOfRoots.lean) | Powers of a product of two square roots. |
| [`Provenance.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Provenance.lean) | Source records of the rules that the proof modules state themselves. |
| [`QuadraticRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuadraticRoot.lean) | A root of `a + b x + c x ^ 2` over ℝ. |
| [`QuarterTurn.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuarterTurn.lean) | `a + b sin r` as a square of a sine, for `a ^ 2 = b ^ 2`. |
| [`QuotientRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuotientRoot.lean) | Roots of a quotient of linear terms. |
| [`QuotientWeight.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/QuotientWeight.lean) | The substitution `y = x ^ n / (a + b x ^ n)` over ℝ. |
| [`RayIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RayIntegral.lean) | The solution of `z F' + B F = B f` that is regular at `0`. |
| [`RePolyLogArctanh.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RePolyLogArctanh.lean) | Powers of `a + b arctanh (c x)` over `d + e x`, over ℝ on both sides of the cut. |
| [`RePolyLogLimit.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RePolyLogLimit.lean) | `re_polylog` is the real part of the polylogarithm on its branch cut. |
| [`ReadsDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReadsDerivative.lean) | The predicates "agree" and "differentiable", and the derivative of an unknown function of `x`: what a rule with these heads means in an interpretation. |
| [`RealDerivatives.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealDerivatives.lean) | Strict derivatives of real functions used by the symbolic derivative. |
| [`RealPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealPowers.lean) | Real powers of powers with arbitrary bases. |
| [`RealRootSigns.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealRootSigns.lean) | Square roots and powers over ℝ where the sign of a constant factor matters. |
| [`RealRule.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealRule.lean) | Substitution rules over ℝ, one point at a time. |
| [`RealSumPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealSumPowers.lean) | Powers of two factors with a real sum. |
| [`RealTrigRule.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RealTrigRule.lean) | Substitutions with a factor `√(cos² w) / cos w`, over ℝ. |
| [`ReciprocalExponent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalExponent.lean) | The substitution `y = x ^ n` where `1/n` is an integer. |
| [`ReciprocalLocalFactor.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalLocalFactor.lean) | The substitution `y = 1/x` with a factor that is constant only near each point. |
| [`ReciprocalPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalPowers.lean) | The substitution `y = 1/x` in products of powers. |
| [`ReciprocalQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalQuadratic.lean) | The substitution `y = 1/x` in powers of `d + e x²`. |
| [`ReciprocalRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalRoots.lean) | Square roots in the derivatives of inverse functions of `1/w`. |
| [`ReciprocalSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReciprocalSubstitution.lean) | The substitution `y = 1/x`. |
| [`ReductionDerivative.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionDerivative.lean) | Reduction formulas with the derivative of an arbitrary function. |
| [`ReductionExponent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionExponent.lean) | Bases of exponents that are linear or quadratic in the variable. |
| [`ReductionFormula.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionFormula.lean) | Results with boundary terms and integrals. |
| [`ReductionScale.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionScale.lean) | Constant factors and endpoints in reduction formulas. |
| [`ReductionTwoIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ReductionTwoIntegrals.lean) | Results with a boundary term, locally constant factors, and up to two integrals. |
| [`RootLeaves.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootLeaves.lean) | More subexpressions for the substitution `y = u ^ (1/k)`. |
| [`RootOfUnitySums.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootOfUnitySums.lean) | Partial fractions of `1 / (1 - y^N)` over the roots of unity. |
| [`RootSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootSubstitution.lean) | The substitution `y = u ^ (1/k)`. |
| [`RootsOfRealSum.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/RootsOfRealSum.lean) | The product of two square roots whose arguments have a real sum. |
| [`ScaledBase.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledBase.lean) | Powers of a positive multiple. |
| [`ScaledConjugatePowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledConjugatePowers.lean) | Powers of a constant multiple of one conjugate factor. |
| [`ScaledRoot.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ScaledRoot.lean) | Powers of `x` in terms of a root of `c x`, over ℝ. |
| [`Secant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Secant.lean) | Secant and cosecant: signs under roots, where cotangent is defined, and corrected rules. |
| [`SegmentPrimitive.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SegmentPrimitive.lean) | Primitives along segments from the origin. |
| [`SharedIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SharedIntegrals.lean) | Integration by parts with an integral in the next integrand. |
| [`SharedTwoIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SharedTwoIntegrals.lean) | Integration by parts where the second integrand contains the first integral. |
| [`SignCalc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SignCalc.lean) | Signs, for both domains. |
| [`Sine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Sine.lean) | Sine and cosine: weights, reductions, half-angle coordinates, and corrected rules. |
| [`SlitCoefficient.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SlitCoefficient.lean) | Square roots of a coefficient that need not be positive. |
| [`SlitRoots.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SlitRoots.lean) | Square roots of products and quotients of slit-plane numbers. |
| [`SlopeIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SlopeIntegral.lean) | `∫₀^z (f t - f 0) / t dt`. |
| [`SqrtRatio.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SqrtRatio.lean) | Functions of `√(1 + u) / √(1 - u)`, over ℂ. |
| [`SqrtRatioCut.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SqrtRatioCut.lean) | `y = √(1 + u)/√(1 - u)` over ℂ off the branch cuts. |
| [`SquareRadicand.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SquareRadicand.lean) | A radicand that is a constant times a square. |
| [`SquareRootCalc.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SquareRootCalc.lean) | Square roots, for both domains. |
| [`Statements.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Statements.lean) | Expression abbreviations and source records used in rule statements. |
| [`SubstitutionBoundaryTerm.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionBoundaryTerm.lean) | A substitution with a boundary term, and powers of a square root. |
| [`SubstitutionByParts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionByParts.lean) | A substitution with an additional term in the result. |
| [`SubstitutionDomain.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionDomain.lean) | Substitution rules whose substitution may have the derivative 0. |
| [`SubstitutionOpenMap.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionOpenMap.lean) | Substitutions with an open map. |
| [`SubstitutionPowers.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionPowers.lean) | Substitutions `y = y(x)` in powers of an unknown function. |
| [`SubstitutionRange.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionRange.lean) | The exact range of a rule that substitutes `y = x ^ n / (a + b x ^ n)`. |
| [`SubstitutionRule.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/SubstitutionRule.lean) | Substitution rules, proved pointwise. |
| [`Syntax.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Syntax.lean) | Tactic abbreviations shared by hand-written proofs. |
| [`TanCarry.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TanCarry.lean) | Integrands of sin and cos with `y = tan(φ) / δ` or `y = cot(φ) / δ`. |
| [`Tangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Tangent.lean) | Tangent and cotangent: linear arguments, sample values, and corrected rules. |
| [`ThreeIntegrals.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/ThreeIntegrals.lean) | Integration by parts with three integrals. |
| [`TrigCarry.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigCarry.lean) | Integrands of sin and cos with `y = γ T(a + k x)`. |
| [`TrigExcluded.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigExcluded.lean) | An unknown function of sin, cos, or cosh, away from the zeros of the derivative. |
| [`TrigReduction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigReduction.lean) | Rules for the trigonometric functions. |
| [`TrigSubstitution.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigSubstitution.lean) | Substitutions `y = T(a + k x) / δ` for a trigonometric or hyperbolic function `T`. |
| [`TrigUnknown.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigUnknown.lean) | An unknown function of a trigonometric or hyperbolic function. |
| [`Trigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Trigonometric.lean) | Derivatives of the trigonometric functions, sample values, and rules with constant residual integrals. |
| [`TrigonometricRadicands.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigonometricRadicands.lean) | Square roots of `a + b sin (c + d x)` near a point, for both domains. |
| [`TrigonometricValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrigonometricValues.lean) | Sines and cosines at small literals over ℂ as real values, and signs of values at 1. |
| [`TrinomialProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrinomialProducts.lean) | Products of powers of `a + b x + c x²` and `a + b x² + c x⁴`: domains, signs, and corrected rules. |
| [`TrinomialSupport.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TrinomialSupport.lean) | Support for the trinomial proofs of section 1.2.3, with their global `simp` lemmas. |
| [`TwoLocalFactors.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/TwoLocalFactors.lean) | Two integrals with factors that are constant near each point. |
| [`VariesQuadratic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/VariesQuadratic.lean) | A quadratic polynomial of a function that varies. |
| [`WeakerConditions.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeakerConditions.lean) | A rule follows from a rule with the same statement and weaker conditions. |
| [`WeightedArccosh.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedArccosh.lean) | Integration by parts for `x^m Z(x)^p (a + b arccosh(c x))^n`. |
| [`WeightedIntegral.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedIntegral.lean) | Results with a locally constant weight. |
| [`WeightedInverseFunction.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedInverseFunction.lean) | Integration by parts for `(f x)^m (d + e x²)^p W^n`. |
| [`WeightedInverseFunctionFree.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedInverseFunctionFree.lean) | Integration by parts for `x^k (d + e x²)^p W^n` without a general power of `x`. |
| [`WeightedPower.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/WeightedPower.lean) | Derivatives of `(d + e x²) ^ p (a + b arcsin (c x)) ^ n` and its relatives. |

## Lemmas of a section or a chapter

| File | About |
|---|---|
| [`C1/S1/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1/Lemmas.lean) | Section 1: numbers that are not integers, points off the branch cut, and records of the source of older rules. |
| [`C1/S1_1/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1/Lemmas.lean) | Section 1.1: a point on the branch cut, and a half that is not an integer. |
| [`C1/S1_1_1_1/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_1_1/Lemmas.lean) | Section 1.1.1.1: a number near -1 has its square off the branch cut. |
| [`C1/S1_1_1_1/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_1_1/RuleLemmas.lean) | Section 1.1.1.1, about the statements of its rules: the power rule. |
| [`C1/S1_1_1_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_1_3/Lemmas.lean) | Section 1.1.1.3: a rule for three powers that lowers the exponent of the middle one. |
| [`C1/S1_1_1_3/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_1_3/RuleLemmas.lean) | Section 1.1.1.3, about the statements of its rules: the proof of list rule 30, which splits the integral in two. |
| [`C1/S1_1_2/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_2/Lemmas.lean) | Section 1.1.2: signs of an exponent, and squares near 1. |
| [`C1/S1_1_2_1/Lemmas/ReciprocalSquare.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_2_1/Lemmas/ReciprocalSquare.lean) | `1/(a + b x²)` and powers of `a + b x²`. |
| [`C1/S1_1_2_4/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_2_4/RuleLemmas.lean) | Section 1.1.2.4, about the statements of its rules: where the results of rules 2 and 3 are undefined. |
| [`C1/S1_1_2_9/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_2_9/Lemmas.lean) | Section 1.1.2.9: a power shifted by one half, as a root. |
| [`C1/S1_1_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_3/Lemmas.lean) | Section 1.1.3: exponents of `x` with the sign changed. |
| [`C1/S1_1_3_2/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_3_2/Lemmas.lean) | Section 1.1.3.2: `1 - x⁴` is positive near 0. |
| [`C1/S1_1_3_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_3_3/Lemmas.lean) | Section 1.1.3.3: where a product of two powers is defined. |
| [`C1/S1_1_3_4/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_3_4/Lemmas.lean) | Section 1.1.3.4: a sum of exponents in `x^m (a + b x^n)^p (c + d x^n)^q`. |
| [`C1/S1_1_3_6/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_1_3_6/Lemmas.lean) | Section 1.1.3.6: sums and differences of integer exponents. |
| [`C1/S1_2/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_2/Lemmas.lean) | Section 1.2: points near -1, and powers of conjugate factors. |
| [`C1/S1_2_1/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_2_1/Lemmas.lean) | Section 1.2.1: the derivative of a quadratic, and the quotient that substitutes for it. |
| [`C1/S1_2_1_1/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_2_1_1/RuleLemmas.lean) | Section 1.2.1.1, about the statements of its rules: what a defined result of rule 1 implies. |
| [`C1/S1_2_1_2/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_2_1_2/Lemmas.lean) | Section 1.2.1.2: raising the power of a quadratic, splitting its root, and order conditions. |
| [`C1/S1_2_1_2/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_2_1_2/RuleLemmas.lean) | Section 1.2.1.2, about the statements of its rules: a quadratic that the conditions of rule 1 make constant, and the proofs of rule 13. |
| [`C1/S1_2_1_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_2_1_3/Lemmas.lean) | Section 1.2.1.3: adding real exponents. |
| [`C1/S1_2_2_1/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_2_2_1/RuleLemmas.lean) | Section 1.2.2.1, about the statements of its rules: where rule 24 is defined. |
| [`C1/S1_2_2_2/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_2_2_2/Lemmas.lean) | Section 1.2.2.2: the quartic `a + b x² + c x⁴`, and shifted exponents of `x`. |
| [`C1/S1_2_2_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_2_2_3/Lemmas.lean) | Section 1.2.2.3: the square of a root, and bounds for its power. |
| [`C1/S1_4_1/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C1/S1_4_1/RuleLemmas.lean) | Section 1.4.1, about the statements of its rules: where the result of rule 56 is defined. |
| [`C2/S2_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C2/S2_3/Lemmas.lean) | Section 2.3: exponentials with a real or complex base: where the exponent varies, and the laws of their powers. |
| [`C2/S2_3/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C2/S2_3/RuleLemmas.lean) | Section 2.3, about the statements of its rules: the corrected form of rule 83. |
| [`C3/S3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C3/S3/Lemmas.lean) | Section 3: antiderivatives of `ln` of a linear function. |
| [`C3/S3_2/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C3/S3_2/Lemmas.lean) | Section 3.2: the record of the source of older rules. |
| [`C3/S3_2_3/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C3/S3_2_3/RuleLemmas.lean) | Section 3.2.3, about the statements of its rules: the corrected form of rule 1 and its proportional factors. |
| [`C3/S3_5/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C3/S3_5/Lemmas.lean) | Section 3.5: reading the exponent `n + 1`. |
| [`C3/S3_5/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C3/S3_5/RuleLemmas.lean) | Section 3.5, about the statements of its rules: the corrected form of rule 41. |
| [`C4/S4/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4/Lemmas.lean) | Section 4: coefficients, signs, and quotients in trigonometric integrands. |
| [`C4/S4_1/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_1/Lemmas.lean) | Section 4.1: poles, and tangent and cotangent in terms of sine and cosine. |
| [`C4/S4_1_12/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_1_12/Lemmas.lean) | Section 4.1.12: the record of the source of older rules. |
| [`C4/S4_1_1_1/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_1_1_1/RuleLemmas.lean) | Section 4.1.1.1, about the statements of its rules: where rule 5 is defined. |
| [`C4/S4_1_2/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_1_2/Lemmas.lean) | Section 4.1.2: the product `√(a + b sin) √(c + d sin)` where the radicands are proportional to conjugates. |
| [`C4/S4_1_2_2/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_1_2_2/Lemmas.lean) | Section 4.1.2.2: changing the signs in a rule with two residual integrals. |
| [`C4/S4_1_6/Lemmas/CosineSineSum.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_1_6/Lemmas/CosineSineSum.lean) | Section 4.1.6: the slopes of `a + b cos θ + c sin θ` and of its logarithm, with `θ = d + e x`. |
| [`C4/S4_1_6/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_1_6/Lemmas.lean) | Section 4.1.6: sample values, and slopes that are not zero. |
| [`C4/S4_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_3/Lemmas.lean) | Section 4.3: integer exponents, and squares of tangent and cotangent. |
| [`C4/S4_3_2_1/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_3_2_1/Lemmas.lean) | Section 4.3.2.1: more integer exponents. |
| [`C4/S4_5/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_5/Lemmas.lean) | Section 4.5: where `a + b csc(e + f x)` under a root is positive. |
| [`C4/S4_7_4/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C4/S4_7_4/Lemmas.lean) | Section 4.7.4: a linear argument that is twice another. |
| [`C5/S5_1/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C5/S5_1/Lemmas.lean) | Section 5.1: where arcsine is differentiable: the argument lies strictly between -1 and 1. |
| [`C5/S5_1_4/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C5/S5_1_4/Lemmas.lean) | Section 5.1.4: a sample point. |
| [`C5/S5_1_4/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C5/S5_1_4/RuleLemmas.lean) | Section 5.1.4, about the statements of its rules: where rules 9 and 10 apply. |
| [`C5/S5_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C5/S5_3/Lemmas.lean) | Section 5.3: the derivative of `arctan(1 / f)`. |
| [`C5/S5_3_7/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C5/S5_3_7/RuleLemmas.lean) | Section 5.3.7, about the statements of its rules: the corrected forms of rules 50 and 52. |
| [`C5/S5_5/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C5/S5_5/Lemmas.lean) | Section 5.5: where arcsine and arccosine are defined over ℝ. |
| [`C6/S6_1_12/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C6/S6_1_12/Lemmas.lean) | Rubi section 6.1.12: lemmas (core v2 layout, docs/core-v2.md). |
| [`C7/S7/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C7/S7/Lemmas.lean) | Section 7: linear arguments, and canceling a factor. |
| [`C7/S7_1/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C7/S7_1/Lemmas.lean) | Section 7.1: taking `d` out of `√(d + e x²)`. |
| [`C7/S7_1_4/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C7/S7_1_4/RuleLemmas.lean) | Section 7.1.4, about the statements of its rules: where rule 5 applies. |
| [`C7/S7_2_4/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C7/S7_2_4/RuleLemmas.lean) | Section 7.2.4, about the statements of its rules: where rule 8 applies, and sample points for the corrected rules 3, 4, 6, and 19. |
| [`C7/S7_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C7/S7_3/Lemmas.lean) | Section 7.3: derivatives of `artanh`, `artanh` as a logarithm, and `exp(n artanh(a x))`. |
| [`C7/S7_3_1/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C7/S7_3_1/Lemmas.lean) | Section 7.3.1: `artanh` as logarithms, and powers of `1 / x`. |
| [`C7/S7_3_6/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C7/S7_3_6/Lemmas.lean) | Section 7.3.6: `exp(n artanh(a x))` as a quotient of powers. |
| [`C7/S7_3_6/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C7/S7_3_6/RuleLemmas.lean) | Section 7.3.6, about the statements of its rules: rule 47 and its remaining integral are defined at different points. |
| [`C7/S7_3_7/RuleLemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C7/S7_3_7/RuleLemmas.lean) | Section 7.3.7, about the statements of its rules: the derivative that rule 20 needs, and the corrected forms of rules 48 and 50. |
| [`C8/S8_3/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C8/S8_3/Lemmas.lean) | Section 8.3: the exponential integrals `Ei` and `E_n`: `ExpIntegralECalc`, for both domains. |
| [`C8/S8_3/Lemmas2.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C8/S8_3/Lemmas2.lean) | Section 8.3: the recurrence of `E_n`: `ExpIntegralEStep`. |
| [`C8/S8_4/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C8/S8_4/Lemmas.lean) | Section 8.4: the sine and cosine integrals, for both domains. |
| [`C8/S8_5/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C8/S8_5/Lemmas.lean) | Section 8.5: the hyperbolic sine and cosine integrals, for both domains. |
| [`C8/S8_6/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C8/S8_6/Lemmas.lean) | Section 8.6: the incomplete gamma function: `IncompleteGammaCalc`, for both domains. |
| [`C8/S8_6/Lemmas2.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C8/S8_6/Lemmas2.lean) | Section 8.6: the powers in the derivative of `Γ(s, x)`: `IncompleteGammaPow`; the functions `Γ` and `ψ`: `GammaCalc`. |
| [`C8/S8_8/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C8/S8_8/Lemmas.lean) | Section 8.8: `ln(1 - z)` in rules with polylogarithms. |
| [`C8/S8_9/Lemmas.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C8/S8_9/Lemmas.lean) | Section 8.9: the product logarithm: `ProductLogCalc`, for both domains, and derivatives of its powers. |
| [`C8/S8_9/Lemmas2.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Rubi/C8/S8_9/Lemmas2.lean) | Section 8.9: where the product logarithm is positive, and that it maps neighborhoods onto neighborhoods. |

## Checks at sample points

| File | About |
|---|---|
| [`Witnesses/Algebraic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/Algebraic.lean) | Checks of rules (algebraic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/Applies.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/Applies.lean) | What it means that a rule applies at a sample point: its conditions hold, and its integrand is defined near the point (in some forms, also nonzero). |
| [`Witnesses/BinomialProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/BinomialProducts.lean) | Checks of rules (binomial products): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/Exponential.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/Exponential.lean) | Checks of rules (exponential): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/General.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/General.lean) | Checks of rules (general): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/HyperbolicSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/HyperbolicSine.lean) | Checks of rules (hyperbolic sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/InverseHyperbolic.lean) | Checks of rules (inverse hyperbolic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseHyperbolicCosine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/InverseHyperbolicCosine.lean) | Checks of rules (inverse hyperbolic cosine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseHyperbolicSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/InverseHyperbolicSine.lean) | Checks of rules (inverse hyperbolic sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseHyperbolicTangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/InverseHyperbolicTangent.lean) | Checks of rules (inverse hyperbolic tangent): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseSine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/InverseSine.lean) | Checks of rules (inverse sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseTangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/InverseTangent.lean) | Checks of rules (inverse tangent): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/InverseTangentSamples.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/InverseTangentSamples.lean) | Points where the rules with inverse tangent, cotangent, and their hyperbolic forms apply. |
| [`Witnesses/InverseTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/InverseTrigonometric.lean) | Checks of rules (inverse trigonometric): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/LogarithmProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/LogarithmProducts.lean) | Checks of rules (logarithm products): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/MiscellaneousAlgebraic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/MiscellaneousAlgebraic.lean) | Checks of rules (miscellaneous algebraic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/MiscellaneousHyperbolic.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/MiscellaneousHyperbolic.lean) | Checks of rules (miscellaneous hyperbolic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/MiscellaneousTrigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/MiscellaneousTrigonometric.lean) | Checks of rules (miscellaneous trigonometric): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/SampleValues.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/SampleValues.lean) | Sample values of the coefficients, and bounds at the sample points, that several files of checks use. |
| [`Witnesses/Secant.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/Secant.lean) | Checks of rules (secant): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/Sine.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/Sine.lean) | Checks of rules (sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/Tangent.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/Tangent.lean) | Checks of rules (tangent): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/TangentSamples.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/TangentSamples.lean) | Points where rules 19 and 20 of section 4.3.9 apply. |
| [`Witnesses/Trigonometric.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/Trigonometric.lean) | Checks of rules (trigonometric): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
| [`Witnesses/TrinomialProducts.lean`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/OSR/Toolkit/Witnesses/TrinomialProducts.lean) | Checks of rules (trinomial products): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. |
