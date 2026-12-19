module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp42HyperRules
public import OSR.Handoff.Lp45HyperRules
public import OSR.Handoff.Lp46HyperRules
public import OSR.IntegrationRec128
public import OSR.IntegrationRec139
public import OSR.IntegrationRec140
public import OSR.IntegrationRec141

@[expose] public section

/-! # Rubi release §7.3.4: powers of affine inverse hyperbolic tangents -/

namespace OSR.Rubi.Section7_3_4

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR.Lp42HyperRules (add mul pow atanh ln cothPolynomialSplit cothLogSplit cothLogDifference)
open OSR.Lp45HyperRules (cothLowerWeight cothRaiseWeight)
open OSR.Lp46HyperRules (cothLowerTwo cothRaiseTwo)
open OSR.IntegrationRec128 (rubi734r132)
open OSR.IntegrationRec139 (rubi734r107 rubi734r130)
open OSR.IntegrationRec140 (rubi734r5)
open OSR.IntegrationRec141 (rubi734r95)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

private abbrev affine (U : Expr) := add (.var "a") (mul (.var "b") U)
private abbrev splitResult := add (mul (.var "a") (.var "I1")) (mul (.var "b") (.var "I2"))

/-- Distribute an affine combination without evaluating or changing its weights. -/
private theorem splitAt (F H J : Expr)
    (point : ∀ env : String → 𝕜, DefinedF I P env F → DefinedF I P env H ∧ DefinedF I P env J ∧
      evalF I P env F = env "a" * evalF I P env H + env "b" * evalF I P env J) :
    AntiderivRecHoldsF I P "x" [] F splitResult [("I1", H), ("I2", J)] := by
  intro env _ t source
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact source.mono fun _ h => (point _ h).1
    · exact source.mono fun _ h => (point _ h).2.1
  · simp [splitResult, DefinedF]
  · have s := slopes ("I1", H) (by simp)
    have u := slopes ("I2", J) (by simp)
    rw [(point _ source.self_of_nhds).2.2]
    simp [splitResult, evalF, recEnv]
    convert (s.const_mul (env "a")).add (u.const_mul (env "b")) using 1

private theorem splitLeft (W U : Expr) :
    AntiderivRecHoldsF I P "x" [] (mul W (affine U)) splitResult [("I1", W), ("I2", mul W U)] := by
  apply splitAt
  intro env h
  refine ⟨h.1, ⟨h.1, h.2.2.2⟩, ?_⟩
  simp only [affine, mul, add, evalF]
  ring

private theorem splitBoth (W U D : Expr) :
    AntiderivRecHoldsF I P "x" [] (mul (mul W (affine U)) D) splitResult
      [("I1", mul W D), ("I2", mul (mul W U) D)] := by
  apply splitAt
  intro env h
  refine ⟨⟨h.1.1, h.2⟩, ⟨⟨h.1.1, h.1.2.2.2⟩, h.2⟩, ?_⟩
  simp only [affine, mul, add, evalF]
  ring

theorem cothPolynomialSplit_holdsF_real : cothPolynomialSplit.HoldsF .real :=
  splitLeft (I := Interp.real) (P := PowerExt.real) _ _

theorem cothPolynomialSplit_holdsF_complex : cothPolynomialSplit.HoldsF .complex :=
  splitLeft (I := Interp.complex) (P := PowerExt.complex) _ _

theorem cothLogSplit_holdsF_real : cothLogSplit.HoldsF .real :=
  splitBoth (I := Interp.real) (P := PowerExt.real) _ _ _

theorem cothLogSplit_holdsF_complex : cothLogSplit.HoldsF .complex :=
  splitBoth (I := Interp.complex) (P := PowerExt.complex) _ _ _

theorem rubi734r132_holdsF_real : rubi734r132.HoldsF .real :=
  splitBoth (I := Interp.real) (P := PowerExt.real) _ _ _

theorem rubi734r132_holdsF_complex : rubi734r132.HoldsF .complex :=
  splitBoth (I := Interp.complex) (P := PowerExt.complex) _ _ _

theorem rubi734r107_holdsF_real : rubi734r107.HoldsF .real :=
  splitLeft (I := Interp.real) (P := PowerExt.real) _ _

theorem rubi734r107_holdsF_complex : rubi734r107.HoldsF .complex :=
  splitLeft (I := Interp.complex) (P := PowerExt.complex) _ _

private theorem slopesNonzero {c d e t : 𝕜} (rel : c ^ 2 * d ^ 2 = e ^ 2)
    (den : d + e * t ≠ 0) : d ≠ 0 ∧ (c ≠ 0 → e ≠ 0) := by
  constructor
  · intro hd
    have he : e = 0 := by simpa [hd] using rel.symm
    exact den (by simp [hd, he])
  · intro hc he
    have hd : d = 0 := by simpa [he, hc] using rel
    exact den (by simp [hd, he])

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
private theorem toIntTwo : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)

omit [CharZero 𝕜] in
private theorem toIntNegOne : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)

omit [CharZero 𝕜] in
private theorem negOneDomain (K : PowerCalc I P) (u : 𝕜) :
    (¬u = 0 ∨ P.powDefined u (-1)) ↔ u ≠ 0 := ⟨K.ne_of_closed_neg_one, Or.inl⟩

omit [CharZero 𝕜] in
private theorem affineRelation (K : PowerCalc I P) (env : String → 𝕜)
    (h : CondF I P env (.eq (add (mul (pow (.var "c") (.int 2)) (pow (.var "d") (.int 2)))
      (mul (.int (-1)) (pow (.var "e") (.int 2)))) (.int 0))) :
    env "c" ^ 2 * env "d" ^ 2 = env "e" ^ 2 := by
  have hh := h.2.2
  simp [add, mul, pow, evalF, K.pow_two] at hh
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hh)

private theorem definedInv (K : PowerCalc I P) (env : String → 𝕜) (U : Expr) :
    DefinedF I P env (pow U (.int (-1))) ↔ DefinedF I P env U ∧ evalF I P env U ≠ 0 := by
  constructor
  · rintro ⟨hu, -, h⟩
    refine ⟨hu, ?_⟩
    rcases h with ⟨_, k, hk, hn⟩ | h
    · have eq : (-1 : ℤ) = k := by
        apply Option.some.inj
        simpa only [evalF, Int.cast_neg, Int.cast_one, toIntNegOne] using hk
      exact hn (by omega)
    · exact K.ne_zero _ _ h
  · rintro ⟨hu, hn⟩
    exact ⟨hu, trivial, Or.inl ⟨rfl, -1, by simp [evalF, toIntNegOne], fun _ => hn⟩⟩

omit [CharZero 𝕜] in
private theorem raiseValue (K : PowerCalc I P) {d e f t m w : 𝕜}
    (hd : d ≠ 0) (hden : d + e * t ≠ 0) (h : P.powDefined (f*t) m) :
    d⁻¹ * (P.pow (f*t) m * w) - e * (d*f)⁻¹ * (P.pow (f*t) (m+1) * w * (d+e*t)⁻¹) =
      P.pow (f*t) m * w * (d+e*t)⁻¹ := by
  have hz := K.ne_zero _ _ h
  have hf := left_ne_zero_of_mul hz
  rw [K.pow_add_one m hz]
  field_simp [hd, hf, hden]
  ring_nf
  have den : t * e + d ≠ 0 := by simpa only [add_comm, mul_comm] using hden
  field_simp [den]
  ring

omit [CharZero 𝕜] in
private theorem lowerValue (K : PowerCalc I P) {d e f t m w : 𝕜}
    (he : e ≠ 0) (hden : d + e * t ≠ 0) (h : P.powDefined (f*t) m) :
    f * e⁻¹ * (P.pow (f*t) (m + -1) * w) -
      d * f * e⁻¹ * (P.pow (f*t) (m + -1) * w * (d+e*t)⁻¹) =
        P.pow (f*t) m * w * (d+e*t)⁻¹ := by
  have hz := K.ne_zero _ _ h
  rw [K.pow_add_neg_one m hz]
  field_simp [he, left_ne_zero_of_mul hz, right_ne_zero_of_mul hz, hden]
  ring

private theorem cothLowerWeight_holdsF (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" cothLowerWeight.conditions cothLowerWeight.body
      cothLowerWeight.result cothLowerWeight.integrals := by
  intro env guards t source
  have rel := affineRelation K env (guards _ (show cothLowerWeight.conditions[2] ∈ _ from List.getElem_mem ..))
  have shift {z : 𝕜} (h : P.powDefined (env "f" * z) (env "m")) :
      P.powDefined (env "f" * z) (env "m" + (-1)) := by
    exact K.defined_add_neg_one h
  have point := source.self_of_nhds
  norm_num [cothLowerWeight, add, mul, pow, atanh, DefinedF, evalF, K.pow_neg_one, toIntNegOne, negOneDomain K] at point
  have nz := slopesNonzero rel point.2
  have hc : env "c" ≠ 0 := by
    intro h
    simp [h] at point
    exact K.ne_zero _ _ point.1.2.1.1 rfl
  have he := nz.2 hc
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [cothLowerWeight, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h <;>
      simp [cothLowerWeight, add, mul, pow, atanh, DefinedF, evalF, K.pow_neg_one, toIntNegOne, negOneDomain K] at h ⊢ <;>
      grind
  · apply Eventually.of_forall
    intro z
    simp [cothLowerWeight, add, mul, pow, atanh, DefinedF, evalF, recEnv, toIntNegOne, negOneDomain K, nz.1, he]
  · have h₁ := slopes cothLowerWeight.integrals[0] (List.getElem_mem ..)
    have h₂ := slopes cothLowerWeight.integrals[1] (List.getElem_mem ..)
    simp [cothLowerWeight, add, mul, pow, atanh, evalF, recEnv, K.pow_neg_one] at h₁ h₂ ⊢
    have d := ((h₁.const_mul (env "f" * (env "e")⁻¹)).sub
      (h₂.const_mul (env "d" * env "f" * (env "e")⁻¹)))
    convert d using 1
    · funext z
      simp [sub_eq_add_neg, neg_mul]
    · symm
      apply lowerValue K he point.2 point.1.1

theorem cothLowerWeight_holdsF_real : cothLowerWeight.HoldsF .real := cothLowerWeight_holdsF PowerCalc.real

theorem cothLowerWeight_holdsF_complex : cothLowerWeight.HoldsF .complex := cothLowerWeight_holdsF PowerCalc.complex

private abbrev monomial (m : Expr) := pow (mul (.var "f") (.var "x")) m
private abbrev linearDen := pow (add (.var "d") (mul (.var "e") (.var "x"))) (.int (-1))
private abbrev linearWeighted (m W : Expr) := mul (monomial m) W
private abbrev squareRelation := Cond.eq
  (add (mul (pow (.var "c") (.int 2)) (pow (.var "d") (.int 2)))
    (mul (.int (-1)) (pow (.var "e") (.int 2)))) (.int 0)

/-- Raise the monomial while keeping the other weight intact. -/
private theorem affineRaise_holdsF (K : PowerCalc I P) (W R : Expr) (cs : List Cond)
    (hr : squareRelation ∈ cs)
    (result : ∀ env : String → 𝕜, env "d" ≠ 0 → env "f" ≠ 0 → DefinedF I P env R ∧
      evalF I P env R = (env "d")⁻¹ * env "I1" - env "e" * (env "d" * env "f")⁻¹ * env "I2") :
    AntiderivRecHoldsF I P "x" cs (mul (linearWeighted (.var "m") W) linearDen) R
      [("I1", linearWeighted (.var "m") W),
       ("I2", mul (linearWeighted (add (.var "m") (.int 1)) W) linearDen)] := by
  intro env guards t source
  have rel := affineRelation K env (guards _ hr)
  have den : env "d" + env "e" * t ≠ 0 := by
    simpa [linearDen, definedInv K, add, mul, DefinedF, evalF, toIntNegOne, negOneDomain K] using (source.self_of_nhds).2
  have hd := (slopesNonzero rel den).1
  have power : P.powDefined (env "f" * t) (env "m") := by
    simpa [linearWeighted, monomial, mul, pow, DefinedF, evalF] using (source.self_of_nhds).1.1
  have hf := left_ne_zero_of_mul (K.ne_zero _ _ power)
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact source.mono fun z h => h.1
    · refine source.mono fun z h => ⟨⟨?_, h.1.2⟩, h.2⟩
      have hm : P.powDefined (env "f" * z) (env "m") := by
        simpa [monomial, mul, pow, DefinedF, evalF] using h.1.1
      simpa [monomial, add, mul, pow, DefinedF, evalF] using K.defined_add_one hm
  · exact Eventually.of_forall fun z =>
      (result _ (by simpa [recEnv] using hd) (by simpa [recEnv] using hf)).1
  · have s₁ := slopes ("I1", linearWeighted (.var "m") W) (by simp)
    have s₂ := slopes ("I2", mul (linearWeighted (add (.var "m") (.int 1)) W) linearDen) (by simp)
    have funEq : (fun z => evalF I P (recEnv env ["I1", "I2"] Φ "x" z) R) =
        fun z => (env "d")⁻¹ * Φ "I1" z - env "e" * (env "d" * env "f")⁻¹ * Φ "I2" z := by
      funext z
      simpa [recEnv] using (result (recEnv env ["I1", "I2"] Φ "x" z)
        (by simpa [recEnv] using hd) (by simpa [recEnv] using hf)).2
    change HasDerivAt (fun z => evalF I P (recEnv env ["I1", "I2"] Φ "x" z) R) _ t
    rw [funEq]
    simp [linearWeighted, monomial, linearDen, add, mul, pow, evalF, K.pow_neg_one] at s₁ s₂ ⊢
    have d := ((s₁.const_mul (env "d")⁻¹).sub
      (s₂.const_mul (env "e" * (env "d" * env "f")⁻¹))).congr_deriv (raiseValue K hd den power)
    convert d using 1
    funext z
    simp [mul_inv_rev]

private theorem cothRaiseWeight_holdsF (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" cothRaiseWeight.conditions cothRaiseWeight.body
      cothRaiseWeight.result cothRaiseWeight.integrals := by
  apply affineRaise_holdsF K _ _ _ (by simp [cothRaiseWeight, squareRelation])
  intro env hd hf
  simp [cothRaiseWeight, add, mul, pow, definedInv K, DefinedF, evalF,
    K.pow_neg_one, toIntNegOne, negOneDomain K, hd, hf, sub_eq_add_neg, neg_mul]

private theorem rubi734r5_holdsF (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi734r5.conditions rubi734r5.body
      rubi734r5.result rubi734r5.integrals := by
  apply affineRaise_holdsF K _ _ _ (by simp [rubi734r5, squareRelation])
  intro env hd hf
  simp [rubi734r5, definedInv K, DefinedF, evalF, K.pow_neg_one, toIntNegOne, negOneDomain K, hd, hf, sub_eq_add_neg, neg_mul]

theorem cothRaiseWeight_holdsF_real : cothRaiseWeight.HoldsF .real := cothRaiseWeight_holdsF PowerCalc.real

theorem cothRaiseWeight_holdsF_complex : cothRaiseWeight.HoldsF .complex := cothRaiseWeight_holdsF PowerCalc.complex

theorem rubi734r5_holdsF_real : rubi734r5.HoldsF .real := rubi734r5_holdsF PowerCalc.real

theorem rubi734r5_holdsF_complex : rubi734r5.HoldsF .complex := rubi734r5_holdsF PowerCalc.complex

/-- Apply the branch formula at the unchanged argument and weight. The two
translated cells place their literal signs differently in the expression tree. -/
private theorem logDifference (W U Uplus Uminus D R : Expr)
    (result : ∀ env, DefinedF I P env R ∧
      evalF I P env R = (2 : 𝕜)⁻¹ * env "I1" + -(2 : 𝕜)⁻¹ * env "I2")
    (plus : ∀ env, DefinedF I P env U → DefinedF I P env Uplus ∧
      evalF I P env Uplus = evalF I P env U)
    (minus : ∀ env, DefinedF I P env U → DefinedF I P env Uminus ∧
      evalF I P env Uminus = -evalF I P env U)
    (branch : ∀ z, I.fnDefined .arctanh z → I.lnDefined (1 + z) ∧ I.lnDefined (1 + -z) ∧
      I.fn .arctanh z = (I.ln (1 + z) - I.ln (1 + -z)) / 2) :
    AntiderivRecHoldsF I P "x" [] (mul (mul W (atanh U)) D) R
      [("I1", mul (mul W (ln (add (.int 1) Uplus))) D),
       ("I2", mul (mul W (ln (add (.int 1) Uminus))) D)] := by
  intro env _ t source
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · refine source.mono fun z h => ⟨⟨h.1.1, ?_⟩, h.2⟩
      obtain ⟨hd, eq⟩ := plus _ h.1.2.1
      exact ⟨⟨trivial, hd⟩, by simpa [add, evalF, eq] using (branch _ h.1.2.2).1⟩
    · refine source.mono fun z h => ⟨⟨h.1.1, ?_⟩, h.2⟩
      obtain ⟨hd, eq⟩ := minus _ h.1.2.1
      exact ⟨⟨trivial, hd⟩, by simpa [add, evalF, eq] using (branch _ h.1.2.2).2.1⟩
  · exact Eventually.of_forall fun z => (result _).1
  · have h₁ := slopes ("I1", mul (mul W (ln (add (.int 1) Uplus))) D) (by simp)
    have h₂ := slopes ("I2", mul (mul W (ln (add (.int 1) Uminus))) D) (by simp)
    have src := source.self_of_nhds
    have e₁ := (branch _ src.1.2.2).2.2
    have e₂ := (plus _ src.1.2.1).2
    have e₃ := (minus _ src.1.2.1).2
    have funEq : (fun z => evalF I P (recEnv env ["I1", "I2"] Φ "x" z) R) =
        fun z => (2 : 𝕜)⁻¹ * Φ "I1" z + -(2 : 𝕜)⁻¹ * Φ "I2" z := by
      funext z
      simpa [recEnv] using (result (recEnv env ["I1", "I2"] Φ "x" z)).2
    change HasDerivAt (fun z => evalF I P (recEnv env ["I1", "I2"] Φ "x" z) R) _ t
    rw [funEq]
    apply ((h₁.const_mul (2 : 𝕜)⁻¹).add (h₂.const_mul (-(2 : 𝕜)⁻¹))).congr_deriv
    simp only [add, mul, ln, atanh, evalF, Int.cast_one, e₁, e₂, e₃]
    ring

private theorem realAtanhLogs (z : ℝ) (h : Interp.real.fnDefined .arctanh z) :
    Interp.real.lnDefined (1 + z) ∧ Interp.real.lnDefined (1 + -z) ∧
      Interp.real.fn .arctanh z = (Interp.real.ln (1 + z) - Interp.real.ln (1 + -z)) / 2 := by
  change -1 < z ∧ z < 1 at h
  have hp : 0 < 1 + z := by linarith [h.1]
  have hm : 0 < 1 - z := by linarith [h.2]
  change 0 < 1 + z ∧ 0 < 1 + -z ∧ Real.artanh z = (Real.log (1+z) - Real.log (1 + -z))/2
  refine ⟨hp, by simpa [sub_eq_add_neg] using hm, ?_⟩
  rw [Real.artanh_eq_half_log ⟨h.1.le, h.2.le⟩, Real.log_div hp.ne' hm.ne', sub_eq_add_neg 1 z]
  ring

private theorem complexAtanhLogs (z : ℂ) (h : Interp.complex.fnDefined .arctanh z) :
    Interp.complex.lnDefined (1 + z) ∧ Interp.complex.lnDefined (1 + -z) ∧
      Interp.complex.fn .arctanh z =
        (Interp.complex.ln (1 + z) - Interp.complex.ln (1 + -z)) / 2 := by
  change (1 + z) ∈ Complex.slitPlane ∧ (1 - z) ∈ Complex.slitPlane at h
  refine ⟨Complex.slitPlane_ne_zero h.1, ?_, ?_⟩
  · change 1 + -z ≠ 0
    simpa [sub_eq_add_neg] using Complex.slitPlane_ne_zero h.2
  · simp [Interp.complex, FnC.arctanh, sub_eq_add_neg]

private theorem cothLogDifference_holdsF (K : PowerCalc I P)
    (branch : ∀ z, I.fnDefined .arctanh z → I.lnDefined (1 + z) ∧ I.lnDefined (1 + -z) ∧
      I.fn .arctanh z = (I.ln (1 + z) - I.ln (1 + -z)) / 2) :
    AntiderivRecHoldsF I P "x" [] cothLogDifference.body cothLogDifference.result
      cothLogDifference.integrals := by
  apply logDifference _ _ _ _ _ _ ?_ ?_ ?_ branch
  · intro env
    norm_num [cothLogDifference, add, mul, pow, DefinedF, evalF, K.pow_neg_one, toIntNegOne, toIntTwo]
  · intro env h
    exact ⟨by simpa [mul, DefinedF] using h, by simp [mul, evalF]⟩
  · intro env h
    refine ⟨?_, ?_⟩
    · simpa [mul, DefinedF] using h
    · simp [mul, evalF]

private theorem rubi734r130_holdsF (K : PowerCalc I P)
    (branch : ∀ z, I.fnDefined .arctanh z → I.lnDefined (1 + z) ∧ I.lnDefined (1 + -z) ∧
      I.fn .arctanh z = (I.ln (1 + z) - I.ln (1 + -z)) / 2) :
    AntiderivRecHoldsF I P "x" [] rubi734r130.body rubi734r130.result
      rubi734r130.integrals := by
  apply logDifference _ _ _ _ _ _ ?_ ?_ ?_ branch
  · intro env
    norm_num [rubi734r130, DefinedF, evalF, K.pow_neg_one, toIntNegOne, toIntTwo]
  · intro env h
    exact ⟨h, rfl⟩
  · intro env h
    refine ⟨?_, ?_⟩
    · simpa [DefinedF] using h
    · simp [evalF, neg_mul]

theorem cothLogDifference_holdsF_real : cothLogDifference.HoldsF .real :=
  cothLogDifference_holdsF PowerCalc.real realAtanhLogs

theorem cothLogDifference_holdsF_complex : cothLogDifference.HoldsF .complex :=
  cothLogDifference_holdsF PowerCalc.complex complexAtanhLogs

theorem rubi734r130_holdsF_real : rubi734r130.HoldsF .real :=
  rubi734r130_holdsF PowerCalc.real realAtanhLogs

theorem rubi734r130_holdsF_complex : rubi734r130.HoldsF .complex :=
  rubi734r130_holdsF PowerCalc.complex complexAtanhLogs

omit [CharZero 𝕜] in
private theorem quadraticSlopes (K : PowerCalc I P) (env : String → 𝕜) (x : 𝕜)
    (h : CondF I P env (.eq (add (mul (pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)))
    (hc : env "c" ≠ 0) (hQ : env "d" + env "e" * x ^ 2 ≠ 0) :
    env "d" ≠ 0 ∧ env "e" ≠ 0 := by
  have hh := h.2.2
  simp [add, mul, pow, evalF, K.pow_two] at hh
  have hd : env "d" ≠ 0 := by
    intro dz
    have ez : env "e" = 0 := by simpa [dz] using hh
    exact hQ (by simp [dz, ez])
  exact ⟨hd, fun ez => by simp [ez, hd, hc] at hh⟩

omit [CharZero 𝕜] in
private theorem quadraticLower (K : PowerCalc I P) {d e t m q w : 𝕜} (ht : t ≠ 0)
    (hQ : d + e * t ^ 2 ≠ 0) (he : e ≠ 0) :
    e⁻¹ * (P.pow t (m + -2) * P.pow (d+e*t^2) (q+1) * w) -
      d * e⁻¹ * (P.pow t (m + -2) * P.pow (d+e*t^2) q * w) =
        P.pow t m * P.pow (d+e*t^2) q * w := by
  rw [K.pow_add_one q hQ, K.pow_add_neg_two m ht]
  field_simp [he, ht]
  ring

omit [CharZero 𝕜] in
private theorem quadraticRaise (K : PowerCalc I P) {d e t m q w : 𝕜} (ht : t ≠ 0)
    (hQ : d + e * t ^ 2 ≠ 0) (hd : d ≠ 0) :
    d⁻¹ * (P.pow t m * P.pow (d+e*t^2) (q+1) * w) -
      e * d⁻¹ * (P.pow t (m+2) * P.pow (d+e*t^2) q * w) =
        P.pow t m * P.pow (d+e*t^2) q * w := by
  rw [K.pow_add_one q hQ, K.pow_add_two m ht]
  field_simp [hd]
  ring

private theorem cothLowerTwo_holdsF (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" cothLowerTwo.conditions cothLowerTwo.body
      cothLowerTwo.result cothLowerTwo.integrals := by
  intro env guards t source
  have rel := guards _ (show cothLowerTwo.conditions[0] ∈ _ from List.getElem_mem ..)
  have point := source.self_of_nhds
  norm_num [cothLowerTwo, OSR.Lp46HyperRules.add, OSR.Lp46HyperRules.mul, OSR.Lp46HyperRules.pow,
    OSR.Lp46HyperRules.atanh, DefinedF, evalF, K.pow_neg_one, K.pow_two,
    toIntNegOne, toIntTwo, negOneDomain K] at point
  have ht : t ≠ 0 := K.ne_zero _ _ point.1.1
  have hQ := K.ne_zero _ _ point.1.2
  have hc : env "c" ≠ 0 := by
    intro h
    simp [h] at point
    exact K.ne_zero _ _ point.2.1.1 rfl
  have nz := quadraticSlopes K env t rel hc hQ
  have shift {z : 𝕜} (h : P.powDefined z (env "m")) : P.powDefined z (env "m" + (-2)) := by
    exact K.defined_add_neg_two h
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [cothLowerTwo, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h <;>
      simp [cothLowerTwo, OSR.Lp46HyperRules.add, OSR.Lp46HyperRules.mul, OSR.Lp46HyperRules.pow,
        OSR.Lp46HyperRules.atanh, DefinedF, evalF, toIntNegOne, toIntTwo] at h ⊢ <;>
      grind [K.defined_add_one]
  · apply Eventually.of_forall
    intro z
    simp [cothLowerTwo, OSR.Lp46HyperRules.add, OSR.Lp46HyperRules.mul, OSR.Lp46HyperRules.pow,
      DefinedF, evalF, recEnv, toIntNegOne, negOneDomain K, nz.1, nz.2]
  · have h₁ := slopes cothLowerTwo.integrals[0] (List.getElem_mem ..)
    have h₂ := slopes cothLowerTwo.integrals[1] (List.getElem_mem ..)
    simp [cothLowerTwo, OSR.Lp46HyperRules.add, OSR.Lp46HyperRules.mul, OSR.Lp46HyperRules.pow,
      OSR.Lp46HyperRules.atanh, evalF, recEnv, K.pow_neg_one, K.pow_two] at h₁ h₂ ⊢
    have d := ((h₁.const_mul (env "e")⁻¹).sub (h₂.const_mul (env "d" * (env "e")⁻¹)))
    convert d using 1
    · funext z
      simp [sub_eq_add_neg, neg_mul]
    · symm
      apply quadraticLower K ht hQ nz.2

theorem cothLowerTwo_holdsF_real : cothLowerTwo.HoldsF .real := cothLowerTwo_holdsF PowerCalc.real

theorem cothLowerTwo_holdsF_complex : cothLowerTwo.HoldsF .complex := cothLowerTwo_holdsF PowerCalc.complex

private abbrev xv := Expr.var "x"
private abbrev quad := add (.var "d") (mul (.var "e") (pow xv (.int 2)))
private abbrev quadWeighted (m q W : Expr) := mul (mul (pow xv m) (pow quad q)) W
private abbrev quadRelation := Cond.eq (add (mul (pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)

/-- Raise both weights using only the common factor and the quadratic identity.
The angle and its power are not differentiated. -/
private theorem quadraticRaise_holdsF (K : PowerCalc I P) (W R : Expr) (cs : List Cond)
    (hr : quadRelation ∈ cs)
    (result : ∀ env : String → 𝕜, env "d" ≠ 0 → DefinedF I P env R ∧
      evalF I P env R = (env "d")⁻¹ * env "I1" - env "e" * (env "d")⁻¹ * env "I2") :
    AntiderivRecHoldsF I P "x" cs (quadWeighted (.var "m") (.var "q") W) R
      [("I1", quadWeighted (.var "m") (add (.var "q") (.int 1)) W),
       ("I2", quadWeighted (add (.var "m") (.int 2)) (.var "q") W)] := by
  intro env guards t source
  have rel := (guards _ hr).2.2
  simp [quadRelation, add, mul, pow, evalF, K.pow_two] at rel
  have project (z : 𝕜) :
      DefinedF I P (Function.update env "x" z) (quadWeighted (.var "m") (.var "q") W) ↔
        (P.powDefined z (env "m") ∧ P.powDefined (env "d" + env "e" * z ^ 2) (env "q")) ∧
          DefinedF I P (Function.update env "x" z) W := by
    norm_num [quadWeighted, quad, xv, add, mul, pow, DefinedF, evalF, K.pow_two, toIntTwo]
  have pt := (project t).mp source.self_of_nhds
  have ht := K.ne_zero _ _ pt.1.1
  have hQ := K.ne_zero _ _ pt.1.2
  have hd : env "d" ≠ 0 := by
    intro dz
    have ez : env "e" = 0 := by simpa [dz] using rel
    exact hQ (by simp [dz, ez])
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    · obtain ⟨⟨hm, hq⟩, hw⟩ := (project z).mp h
      simpa [quadWeighted, quad, xv, add, mul, pow, DefinedF, evalF, K.pow_two, toIntTwo] using
        And.intro (And.intro hm (K.defined_add_one hq)) hw
    · obtain ⟨⟨hm, hq⟩, hw⟩ := (project z).mp h
      simpa [quadWeighted, quad, xv, add, mul, pow, DefinedF, evalF, K.pow_two, toIntTwo] using
        And.intro (And.intro (K.defined_add_two hm) hq) hw
  · exact Eventually.of_forall fun z => (result _ (by simpa [recEnv] using hd)).1
  · have s₁ := slopes ("I1", quadWeighted (.var "m") (add (.var "q") (.int 1)) W) (by simp)
    have s₂ := slopes ("I2", quadWeighted (add (.var "m") (.int 2)) (.var "q") W) (by simp)
    have funEq : (fun z => evalF I P (recEnv env ["I1", "I2"] Φ "x" z) R) =
        fun z => (env "d")⁻¹ * Φ "I1" z - env "e" * (env "d")⁻¹ * Φ "I2" z := by
      funext z
      simpa [recEnv] using (result (recEnv env ["I1", "I2"] Φ "x" z) (by simpa [recEnv] using hd)).2
    change HasDerivAt (fun z => evalF I P (recEnv env ["I1", "I2"] Φ "x" z) R) _ t
    rw [funEq]
    simp [quadWeighted, quad, xv, add, mul, pow, evalF, K.pow_two] at s₁ s₂ ⊢
    exact ((s₁.const_mul (env "d")⁻¹).sub (s₂.const_mul (env "e" * (env "d")⁻¹))).congr_deriv
      (quadraticRaise K ht hQ hd)

private theorem cothRaiseTwo_holdsF (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" cothRaiseTwo.conditions cothRaiseTwo.body
      cothRaiseTwo.result cothRaiseTwo.integrals := by
  apply quadraticRaise_holdsF K _ _ _ (by simp [cothRaiseTwo, quadRelation])
  intro env hd
  simp [cothRaiseTwo, OSR.Lp46HyperRules.add, OSR.Lp46HyperRules.mul, OSR.Lp46HyperRules.pow,
    DefinedF, evalF, K.pow_neg_one, toIntNegOne, negOneDomain K, hd, sub_eq_add_neg, neg_mul]

private theorem rubi734r95_holdsF (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi734r95.conditions rubi734r95.body
      rubi734r95.result rubi734r95.integrals := by
  apply quadraticRaise_holdsF K _ _ _ (by simp [rubi734r95, quadRelation])
  intro env hd
  simp [rubi734r95, DefinedF, evalF, K.pow_neg_one, toIntNegOne,
    negOneDomain K, hd, sub_eq_add_neg, neg_mul]

theorem cothRaiseTwo_holdsF_real : cothRaiseTwo.HoldsF .real := cothRaiseTwo_holdsF PowerCalc.real

theorem cothRaiseTwo_holdsF_complex : cothRaiseTwo.HoldsF .complex := cothRaiseTwo_holdsF PowerCalc.complex

theorem rubi734r95_holdsF_real : rubi734r95.HoldsF .real := rubi734r95_holdsF PowerCalc.real

theorem rubi734r95_holdsF_complex : rubi734r95.HoldsF .complex := rubi734r95_holdsF PowerCalc.complex

end OSR.Rubi.Section7_3_4
