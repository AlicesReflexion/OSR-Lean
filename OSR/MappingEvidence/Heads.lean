module

public import OSR.Heads.Binomial
public import OSR.Heads.Comparison
public import OSR.Heads.DomainConditions
public import OSR.Heads.EulerGamma
public import OSR.Heads.Gamma
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.IntegerPart
public import OSR.Heads.Nonconstant
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

/-!
# The head symbols: the properties of their meanings

Obligations of the settled heads (`OSRExport/SettledHeads.lean`) that are not already in the head's own
module or in Mathlib.  No rule imports this module.
-/

namespace OSR.MappingEvidence

open OSR.Heads Polynomial MeasureTheory Filter Topology

variable {α : Type} [Field α] [CharZero α]

/-- `hypergeo0#gamma` over ℂ: Euler's integral (DLMF 5.2.1). -/
theorem gamma_complex_cmp {z : ℂ} (h : 0 < z.re) :
    Complex.Gamma z = ∫ t in Set.Ioi (0 : ℝ), ((-t).exp : ℂ) * (t : ℂ) ^ (z - 1) :=
  Complex.Gamma_eq_integral h

/-- `hypergeo0#gamma` over ℝ. -/
theorem gamma_real_cmp {x : ℝ} (h : 0 < x) :
    Real.Gamma x = ∫ t in Set.Ioi (0 : ℝ), (-t).exp * t ^ (x - 1) :=
  Real.Gamma_eq_integral h

/-- `nums1#gamma`: the limit of `1 + 1/2 + … + 1/n - log n`. -/
theorem eulerGamma_cmp : Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℝ) - Real.log n) atTop
    (𝓝 Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-- `combinat1#binomial`: `n! / (m! (n - m)!)`. -/
theorem binomial_cmp {n m : ℕ} (h : m ≤ n) :
    ((natValue (n : α)).choose (natValue (m : α)) : α) = n.factorial / (m.factorial * (n - m).factorial) := by
  have h1 : (n.choose m * m.factorial * (n - m).factorial : α) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h2 : ∀ k : ℕ, (k.factorial : α) ≠ 0 := fun k => Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [natValue_cast, natValue_cast, eq_div_iff (mul_ne_zero (h2 _) (h2 _)), ← h1, mul_assoc]

/-- `Numerator` and `Denominator` are those of the value in lowest terms: `v = p/q` with `q > 0` and `p`
and `q` coprime determines both. -/
theorem numerator_denominator (p : ℤ) {q : ℕ} (hq : q ≠ 0) (h : p.natAbs.Coprime q) :
    ratValue? ((p : α) / q) = some ⟨p, q, hq, h⟩ := by
  rw [← ratValue?_cast (α := α) ⟨p, q, hq, h⟩, Rat.cast_def]

/-- A polynomial function is the sum of its coefficients times powers, up to the degree. -/
theorem coeff_expon {f : α → α} (h : IsPolyFn f) (v : α) :
    f v = ∑ k ∈ Finset.range ((toPoly f).natDegree + 1), (toPoly f).coeff k * v ^ k := by
  have : Infinite α := Infinite.of_injective ((↑) : ℕ → α) Nat.cast_injective
  obtain ⟨p, hp⟩ := h
  rw [toPoly_eq hp, hp v, Polynomial.eval_eq_sum_range]

omit [CharZero α] in
/-- The degree is the largest exponent with a coefficient that is not `0`. -/
theorem expon_coeff_ne_zero {f : α → α} (h : toPoly f ≠ 0) :
    (toPoly f).coeff (toPoly f).natDegree ≠ 0 ∧
      ∀ k, (toPoly f).natDegree < k → (toPoly f).coeff k = 0 :=
  ⟨by simpa using h, fun _ hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk⟩

/-- `P = Q * PolynomialQuotient[P, Q] + PolynomialRemainder[P, Q]`. -/
theorem quotient_remainder {f g : α → α} (hf : IsPolyFn f) (hg : IsPolyFn g) (v : α) :
    f v = g v * (toPoly f / toPoly g).eval v + (toPoly f % toPoly g).eval v := by
  have : Infinite α := Infinite.of_injective ((↑) : ℕ → α) Nat.cast_injective
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  rw [toPoly_eq hp, toPoly_eq hq, hp v, hq v, ← Polynomial.eval_mul, ← Polynomial.eval_add,
    EuclideanDomain.div_add_mod]

omit [CharZero α] in
/-- The remainder has a smaller degree than the divisor. -/
theorem remainder_degree {f g : α → α} (h : toPoly g ≠ 0) :
    (toPoly f % toPoly g).degree < (toPoly g).degree :=
  Polynomial.degree_mod_lt _ h

/-- `IntPart` rounds toward `0`: `v - IntPart[v]` has the sign of `v` and is smaller than `1`. -/
theorem intPart_spec (v : ℝ) : |v - intPart v| < 1 ∧ 0 ≤ v * (v - intPart v) := by
  unfold intPart
  split_ifs with h
  · have h1 := Int.floor_le v
    have h2 := Int.lt_floor_add_one v
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, mul_nonneg h (by linarith)⟩
  · have h1 := Int.le_ceil v
    have h2 := Int.ceil_lt_add_one v
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩

/-- `osr1#nonconstant` can be satisfied: `x` is constant near no point. -/
theorem nonconstant_id (𝕜 : Type) [RCLike 𝕜] (t : 𝕜) : ¬∀ᶠ v in 𝓝 t, v = t := fun h => by
  obtain ⟨v, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {t}ᶜ ∈ 𝓝[≠] t)).exists
  exact h2 h1

/-- What a predicate of functions of `x` says. -/
def Holds {𝕜 : Type} (m : Meaning 𝕜) (fs : List (PFun 𝕜)) : Prop :=
  match m with
  | .predicate p => p fs []
  | _ => False

/-- `osr1#defined_near[u, y]` holds if `u` is defined everywhere. -/
theorem definedNear_total {𝕜 : Type} [RCLike 𝕜] {u : PFun 𝕜} (hu : ∀ t, u.dom t) (y : PFun 𝕜) :
    Holds definedNearMeaning [u, y] :=
  fun _ _ => .of_forall hu

/-- `osr1#open_domain[u]` implies `osr1#defined_near[u, y]`, also where the derivative of `y` is 0. -/
theorem openDomain_definedNear {𝕜 : Type} [RCLike 𝕜] {u : PFun 𝕜} (hu : Holds openDomainMeaning [u])
    (y : PFun 𝕜) : Holds definedNearMeaning [u, y] :=
  fun _ h => hu _ h.self_of_nhds.2

end OSR.MappingEvidence
