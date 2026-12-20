module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp47HyperRules
public import OSR.IntegrationNum1.InverseHyperbolic
public import OSR.IntegrationRec131
public import OSR.IntegrationRec136
public import OSR.Handoff.Lp48HyperRules
public import OSR.SymDeriv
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

/-! ## Further release recurrences -/

open OSR.IntegrationNum1 (rubi734r1Nondeg rubi734r9Nondeg rubi734r15Nondeg rubi734r16Nondeg rubi734r103Nondeg rubi734r104Nondeg)
open OSR.Lp47HyperRules (cothPosQuad)

omit [CharZero 𝕜] in
private theorem rubi734r1Nondeg_holdsF (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi734r1Nondeg.conditions rubi734r1Nondeg.body
      rubi734r1Nondeg.result rubi734r1Nondeg.integrals := by
  intro env guards t source
  have he : env "e" ≠ 0 := by
    simpa [rubi734r1Nondeg, evalF] using
      (guards _ (show rubi734r1Nondeg.conditions[4] ∈ _ from List.getElem_mem ..)).2.2
  have point := source.self_of_nhds
  norm_num [rubi734r1Nondeg, DefinedF, evalF, K.pow_neg_one, toIntNegOne, negOneDomain K] at point
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [rubi734r1Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h <;>
      simp [rubi734r1Nondeg, DefinedF, evalF, K.pow_neg_one, toIntNegOne, negOneDomain K] at h ⊢ <;>
      first | exact ⟨K.defined_add_neg_one h.1.1, h.1.2⟩ |
        exact ⟨⟨K.defined_add_neg_one h.1.1, h.1.2⟩, h.2⟩
  · apply Eventually.of_forall
    intro z
    simp [rubi734r1Nondeg, DefinedF, evalF, recEnv, toIntNegOne, negOneDomain K, he]
  · have h₁ := slopes rubi734r1Nondeg.integrals[0] (List.getElem_mem ..)
    have h₂ := slopes rubi734r1Nondeg.integrals[1] (List.getElem_mem ..)
    simp [rubi734r1Nondeg, evalF, recEnv, K.pow_neg_one] at h₁ h₂ ⊢
    have d := ((h₁.const_mul (env "f" * (env "e")⁻¹)).sub
      (h₂.const_mul (env "d" * env "f" * (env "e")⁻¹)))
    convert d using 1
    · funext z
      simp [sub_eq_add_neg, neg_mul]
    · exact (lowerValue K he point.2 point.1.1).symm

theorem rubi734r1Nondeg_holdsF_real : rubi734r1Nondeg.HoldsF .real := rubi734r1Nondeg_holdsF PowerCalc.real

theorem rubi734r1Nondeg_holdsF_complex : rubi734r1Nondeg.HoldsF .complex := rubi734r1Nondeg_holdsF PowerCalc.complex

/-- The direct and reciprocal arguments have the same affine-angle derivative. -/
private structure AtanhCalc (I : Interp 𝕜) : Prop where
  deriv : ∀ u : 𝕜, I.fnDefined .arctanh u → HasDerivAt (I.fn .arctanh) (1 - u ^ 2)⁻¹ u
  nonzero : ∀ u : 𝕜, I.fnDefined .arctanh u → 1 - u ^ 2 ≠ 0

private theorem realAtanhCalc : AtanhCalc Interp.real where
  deriv u h := IntegrationRec131.hasDerivAt_artanh h.1 h.2
  nonzero u h := by
    change -1 < u ∧ u < 1 at h
    rw [show 1 - u^2 = (1+u)*(1-u) by ring]
    exact mul_ne_zero (by linarith [h.1]) (by linarith [h.2])

private theorem complexAtanhCalc : AtanhCalc Interp.complex where
  deriv u h := by
    simpa [zpow_ofNat, one_div] using (SymDeriv.Calc.complex.arctanh u h).hasDerivAt
  nonzero u h := by
    change (1 + u) ∈ Complex.slitPlane ∧ (1 - u) ∈ Complex.slitPlane at h
    rw [show 1 - u^2 = (1+u)*(1-u) by ring]
    exact mul_ne_zero (Complex.slitPlane_ne_zero h.1) (Complex.slitPlane_ne_zero h.2)

omit [CharZero 𝕜] in
private theorem angleSlope (C : AtanhCalc I) {a b c t : 𝕜}
    (h : I.fnDefined .arctanh (c * t)) :
    HasDerivAt (fun z => a + b * I.fn .arctanh (c * z)) (b * c / (1 - (c*t)^2)) t := by
  have line : HasDerivAt (fun z => c * z) c t := by simpa using (hasDerivAt_id t).const_mul c
  refine ((((C.deriv _ h).comp t line).const_mul b).const_add a).congr_deriv ?_
  ring

omit [CharZero 𝕜] in
private theorem reciprocalAngleSlope (C : AtanhCalc I) {a b c t : 𝕜}
    (hn : c * t ≠ 0) (hd : 1 - (c*t)^2 ≠ 0) (h : I.fnDefined .arctanh ((c * t)⁻¹)) :
    HasDerivAt (fun z => a + b * I.fn .arctanh ((c * z)⁻¹)) (b * c / (1 - (c*t)^2)) t := by
  have line : HasDerivAt (fun z => c * z) c t := by simpa using (hasDerivAt_id t).const_mul c
  refine ((((C.deriv _ h).comp t (line.inv hn)).const_mul b).const_add a).congr_deriv ?_
  have hInv := C.nonzero _ h
  generalize c * t = u at hn hd hInv ⊢
  have hu : -1 + u^2 ≠ 0 := by
    intro hz
    apply hd
    linear_combination -hz
  field_simp [hn, hd, hInv]
  ring_nf
  field_simp [hu]
  ring

omit [CharZero 𝕜] in
private theorem quadFactor {c d e z : 𝕜} (rel : c^2*d + e = 0) :
    d + e*z^2 = d * (1 - (c*z)^2) := by
  have he : e = -(c^2*d) := by linear_combination rel
  rw [he]
  ring

/-- Integration by parts for a quadratic weight times an affine angle. The
angle is supplied by its slope, so this covers both inverse-tangent arguments. -/
private theorem positiveQuadSlope (K : PowerCalc I P) {b c d e q t : 𝕜}
    {A Φ : 𝕜 → 𝕜} (rel : c^2*d + e = 0)
    (hQ : P.powDefined (d + e*t^2) q) (hn : 2*c*q*(2*q+1) ≠ 0)
    (hA : HasDerivAt A (b*c/(1-(c*t)^2)) t)
    (hΦ : HasDerivAt Φ (P.pow (d+e*t^2) (q + -1) * A t) t) :
    HasDerivAt (fun z => b * P.pow (d+e*z^2) q * (2*c*q*(2*q+1))⁻¹ +
      z * P.pow (d+e*z^2) q * A z * (2*q+1)⁻¹ + 2*d*q*(2*q+1)⁻¹ * Φ z)
      (P.pow (d+e*t^2) q * A t) t := by
  have base := K.ne_zero _ _ hQ
  have hden : 1 - (c*t)^2 ≠ 0 :=
    right_ne_zero_of_mul (show d * (1 - (c*t)^2) ≠ 0 by rwa [← quadFactor rel])
  have hlast := right_ne_zero_of_mul hn
  have hfirst := left_ne_zero_of_mul hn
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul hfirst)
  have hq := right_ne_zero_of_mul hfirst
  have quad : HasDerivAt (fun z => d+e*z^2) (e*(2*t)) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul e).const_add d)
  have pw : HasDerivAt (fun z => P.pow (d+e*z^2) q)
      (q * P.pow (d+e*t^2) (q + -1) * (e*(2*t))) t := by
    simpa [sub_eq_add_neg] using K.hasDerivAt_comp (f := fun z => d+e*z^2) (t := t) hQ quad
  have ans := (((pw.const_mul b).mul_const (2*c*q*(2*q+1))⁻¹).add
    ((((hasDerivAt_id t).mul pw).mul hA).mul_const (2*q+1)⁻¹)).add
      (hΦ.const_mul (2*d*q*(2*q+1)⁻¹))
  refine ans.congr_deriv ?_
  simp only [Pi.mul_apply, id_eq, one_mul]
  have shift : P.pow (d+e*t^2) q = P.pow (d+e*t^2) (q + -1) * (d+e*t^2) := by
    simpa only [sub_eq_add_neg] using K.pow_eq_sub_one_mul q base
  rw [shift]
  generalize P.pow (d+e*t^2) (q + -1) = w
  have eqE : e = -(c^2*d) := by linear_combination rel
  rw [quadFactor (z := t) rel, eqE]
  have hn' : 1 + q*2 ≠ 0 := by simpa only [add_comm, mul_comm] using hlast
  have hd' : 1 - c^2*t^2 ≠ 0 := by simpa only [mul_pow] using hden
  field_simp [hc, hq, hden, hlast]
  ring_nf
  field_simp [hn', hd']
  ring

private abbrev quadraticBase := add (.var "d") (mul (.var "e") (pow (.var "x") (.int 2)))
private abbrev quadraticRelation := Cond.eq
  (add (mul (pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)
private abbrev qPlus := add (mul (.int 2) (.var "q")) (.int 1)
private abbrev qDen := mul (mul (mul (.int 2) (.var "c")) (.var "q")) qPlus
private abbrev positiveQuadResult (U : Expr) :=
  add (add (mul (mul (.var "b") (pow quadraticBase (.var "q"))) (pow qDen (.int (-1))))
    (mul (mul (mul (.var "x") (pow quadraticBase (.var "q"))) (affine U)) (pow qPlus (.int (-1)))))
    (mul (mul (mul (mul (.int 2) (.var "d")) (.var "q")) (pow qPlus (.int (-1)))) (.var "I1"))

private abbrev cx := mul (.var "c") (.var "x")
private abbrev inverseCx := pow cx (.int (-1))

private theorem positiveQuad_holdsF (K : PowerCalc I P) (U : Expr) (cs : List Cond)
    (relMem : quadraticRelation ∈ cs)
    (denNZ : ∀ (env : String → 𝕜) (t : 𝕜), (∀ g ∈ cs, CondF I P env g) →
      DefinedF I P (Function.update env "x" t) U → 2 * env "c" * env "q" * (2 * env "q" + 1) ≠ 0)
    (angle : ∀ (env : String → 𝕜) (t : 𝕜), DefinedF I P (Function.update env "x" t) U →
      1 - (env "c" * t)^2 ≠ 0 →
      HasDerivAt (fun z => env "a" + env "b" * evalF I P (Function.update env "x" z) U)
        (env "b" * env "c" / (1 - (env "c" * t)^2)) t)
    (angleEval : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (z : 𝕜),
      evalF I P (recEnv env ["I1"] Φ "x" z) U = evalF I P (Function.update env "x" z) U)
    (angleDef : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (z : 𝕜),
      DefinedF I P (Function.update env "x" z) U → DefinedF I P (recEnv env ["I1"] Φ "x" z) U) :
    AntiderivRecHoldsF I P "x" cs (mul (pow quadraticBase (.var "q")) (affine U))
      (positiveQuadResult U)
      [("I1", mul (pow quadraticBase (add (.var "q") (mul (.int (-1)) (.int 1)))) (affine U))] := by
  intro env guards t source
  have rel := (guards _ relMem).2.2
  norm_num [quadraticRelation, add, mul, pow, evalF, K.pow_two] at rel
  have src := source.self_of_nhds
  norm_num [quadraticBase, affine, add, mul, pow, evalF, DefinedF, K.pow_two] at src
  have hn := denNZ env t guards src.2
  have hlast := right_ne_zero_of_mul hn
  have base := K.ne_zero _ _ src.1
  have hden : 1 - (env "c" * t)^2 ≠ 0 :=
    right_ne_zero_of_mul (show env "d" * (1 - (env "c" * t)^2) ≠ 0 by rwa [← quadFactor rel])
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    norm_num [quadraticBase, affine, add, mul, pow, evalF, DefinedF, K.pow_two] at hz ⊢
    exact ⟨K.defined_add_neg_one hz.1, hz.2⟩
  · filter_upwards [source] with z hz
    norm_num [quadraticBase, affine, add, mul, pow, evalF, DefinedF, K.pow_two] at hz
    have h := angleDef env Φ z hz.2
    simp only [recEnv, List.mem_singleton] at h
    simp [positiveQuadResult, quadraticBase, qPlus, qDen, affine, add, mul, pow, evalF, DefinedF,
      recEnv, K.pow_two, toIntNegOne, negOneDomain K, hn, hlast, hz.1, h]
  · have h := slopes _ (List.mem_singleton_self _)
    norm_num [quadraticBase, affine, add, mul, pow, evalF, K.pow_two] at h
    have ans := positiveQuadSlope K rel src.1 hn (angle env t src.2 hden) h
    simp only [positiveQuadResult, quadraticBase, qPlus, qDen, affine, add, mul, pow, evalF,
      List.map_cons, List.map_nil, angleEval env Φ, K.pow_two, K.pow_neg_one] at ⊢
    simpa [recEnv, K.pow_two, K.pow_neg_one] using ans

private theorem rubi734r9Nondeg_holdsF (K : PowerCalc I P) (C : AtanhCalc I) :
    AntiderivRecHoldsF I P "x" rubi734r9Nondeg.conditions rubi734r9Nondeg.body
      rubi734r9Nondeg.result rubi734r9Nondeg.integrals := by
  refine positiveQuad_holdsF K (atanh cx) _ (List.getElem_mem (l := rubi734r9Nondeg.conditions) (n := 0) (by decide)) ?_ ?_ ?_ ?_
  · intro env _ guards _
    simpa [rubi734r9Nondeg, qDen, qPlus, mul, add, evalF] using
      (guards _ (show rubi734r9Nondeg.conditions[2] ∈ _ from List.getElem_mem ..)).2.2
  · intro env t h _
    exact angleSlope C h.2
  · intros; rfl
  · intros; assumption

theorem rubi734r9Nondeg_holdsF_real : rubi734r9Nondeg.HoldsF .real :=
  rubi734r9Nondeg_holdsF PowerCalc.real realAtanhCalc

theorem rubi734r9Nondeg_holdsF_complex : rubi734r9Nondeg.HoldsF .complex :=
  rubi734r9Nondeg_holdsF PowerCalc.complex complexAtanhCalc

private theorem cothPosQuad_holdsF (K : PowerCalc I P) (C : AtanhCalc I)
    (hQ : ∀ q : 𝕜, I.lt 0 q → q ≠ 0 ∧ 2*q+1 ≠ 0) :
    AntiderivRecHoldsF I P "x" cothPosQuad.conditions cothPosQuad.body
      cothPosQuad.result cothPosQuad.integrals := by
  refine positiveQuad_holdsF K (atanh inverseCx) _ (List.getElem_mem (l := cothPosQuad.conditions) (n := 0) (by decide)) ?_ ?_ ?_ ?_
  · intro env t guards h
    have hn := ((definedInv K _ cx).mp h.1).2
    have hq := (guards _ (show cothPosQuad.conditions[1] ∈ _ from List.getElem_mem ..)).2.2
    have nq := hQ (env "q") (by simpa [cothPosQuad, evalF] using hq)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hn)) nq.1) nq.2
  · intro env t h hd
    have hn : env "c" * t ≠ 0 := ((definedInv K _ cx).mp h.1).2
    have ha : I.fnDefined .arctanh ((env "c" * t)⁻¹) := by
      simpa [inverseCx, cx, atanh, mul, pow, evalF, K.pow_neg_one] using h.2
    simpa [inverseCx, cx, atanh, mul, pow, evalF, K.pow_neg_one] using reciprocalAngleSlope C (a := env "a") hn hd ha
  · intros; rfl
  · intros; assumption

theorem cothPosQuad_holdsF_real : cothPosQuad.HoldsF .real := by
  apply cothPosQuad_holdsF PowerCalc.real realAtanhCalc
  intro q h
  change 0 < q at h
  exact ⟨by linarith, by linarith⟩

theorem cothPosQuad_holdsF_complex : cothPosQuad.HoldsF .complex := by
  apply cothPosQuad_holdsF PowerCalc.complex complexAtanhCalc
  intro q h
  have hr : 0 < q.re := by
    simpa [Interp.complex] using h.2.2
  constructor <;> intro eq <;> have eqr := congrArg Complex.re eq <;>
    simp [Complex.add_re, Complex.mul_re] at eqr <;> linarith

private abbrev angleDen := add (.int 1)
  (mul (mul (.int (-1)) (pow (.var "c") (.int 2))) (pow (.var "x") (.int 2)))
private abbrev quadraticNext := pow quadraticBase (add (.var "q") (.int 1))
private abbrev linearQuadDen := mul (mul (.int 2) (.var "e")) (add (.var "q") (.int 1))
private abbrev linearQuadResult (U : Expr) :=
  add (mul (mul quadraticNext (affine U)) (pow linearQuadDen (.int (-1))))
    (mul (mul (mul (mul (.int (-1)) (.var "b")) (.var "c")) (pow linearQuadDen (.int (-1)))) (.var "I1"))

private theorem linearQuad_holdsF (K : PowerCalc I P) (U : Expr) (cs : List Cond)
    (hn : Cond.ne linearQuadDen (.int 0) ∈ cs)
    (angle : ∀ (env : String → 𝕜) (t : 𝕜), DefinedF I P (Function.update env "x" t) U →
      (1 - (env "c" * t)^2 ≠ 0) ∧
      HasDerivAt (fun z => env "a" + env "b" * evalF I P (Function.update env "x" z) U)
        (env "b" * env "c" / (1 - (env "c" * t)^2)) t)
    (angleEval : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (z : 𝕜),
      evalF I P (recEnv env ["I1"] Φ "x" z) U = evalF I P (Function.update env "x" z) U)
    (angleDef : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (z : 𝕜),
      DefinedF I P (Function.update env "x" z) U → DefinedF I P (recEnv env ["I1"] Φ "x" z) U) :
    AntiderivRecHoldsF I P "x" cs (mul (mul (.var "x") (pow quadraticBase (.var "q"))) (affine U))
      (linearQuadResult U) [("I1", mul quadraticNext (pow angleDen (.int (-1))))] := by
  intro env guards t source
  have guard := (guards _ hn).2.2
  simp only [linearQuadDen, add, mul, evalF, Int.cast_ofNat, Int.cast_one, Int.cast_zero] at guard
  have src := source.self_of_nhds
  norm_num [quadraticBase, affine, add, mul, pow, evalF, DefinedF, K.pow_two] at src
  have normalize (z : 𝕜) : 1 + -(env "c"^2 * z^2) = 1 - (env "c" * z)^2 := by ring
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    norm_num [quadraticBase, affine, add, mul, pow, evalF, DefinedF, K.pow_two] at hz
    have hp := K.defined_add_one hz.1
    have hd := (angle env z hz.2).1
    simpa [quadraticNext, quadraticBase, angleDen, mul, add, pow, DefinedF, evalF, K.pow_two,
      toIntNegOne, negOneDomain K, normalize, neg_mul] using And.intro hp hd
  · filter_upwards [source] with z hz
    norm_num [quadraticBase, affine, add, mul, pow, evalF, DefinedF, K.pow_two] at hz
    have h := angleDef env Φ z hz.2
    simp only [recEnv, List.mem_singleton] at h
    have hp := K.defined_add_one hz.1
    simp [linearQuadResult, linearQuadDen, quadraticNext, quadraticBase, affine, add, mul, pow, evalF,
      DefinedF, recEnv, K.pow_two, toIntNegOne, negOneDomain K, guard, hp, h]
  · have h := slopes _ (List.mem_singleton_self _)
    norm_num [quadraticNext, quadraticBase, angleDen, mul, add, pow, evalF, K.pow_two, K.pow_neg_one,
      normalize, neg_mul] at h
    have quad : HasDerivAt (fun z => env "d"+env "e"*z^2) (env "e"*(2*t)) t := by
      simpa using (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pw := K.hasDerivAt_comp (f := fun z => env "d"+env "e"*z^2) (t := t)
      (K.defined_add_one src.1) quad
    have ans := (((pw.mul (angle env t src.2).2).mul_const (2*env "e"*(env "q"+1))⁻¹).add
      (h.const_mul (-env "b" * env "c" * (2*env "e"*(env "q"+1))⁻¹)))
    simp only [linearQuadResult, quadraticNext, linearQuadDen, quadraticBase, affine, add, mul, pow,
      evalF, List.map_cons, List.map_nil, angleEval env Φ, K.pow_two, K.pow_neg_one]
    convert ans using 1
    · funext z
      simp [recEnv, K.pow_two, K.pow_neg_one]
    · symm
      simp [K.pow_two, K.pow_neg_one, Pi.mul_apply]
      have scale : (env "q" + 1) * (env "e" * (2 * t)) * (2 * env "e" * (env "q"+1))⁻¹ = t := by
        calc
          _ = (2 * env "e" * (env "q"+1)) * (2 * env "e" * (env "q"+1))⁻¹ * t := by ring
          _ = t := by rw [mul_inv_cancel₀ guard, one_mul]
      simp only [div_eq_mul_inv, mul_inv_rev] at scale ⊢
      linear_combination (P.pow (env "d"+env "e"*t^2) (env "q") *
        (env "a" + env "b" * evalF I P (Function.update env "x" t) U)) * scale

private theorem rubi734r103Nondeg_holdsF (K : PowerCalc I P) (C : AtanhCalc I) :
    AntiderivRecHoldsF I P "x" rubi734r103Nondeg.conditions rubi734r103Nondeg.body
      rubi734r103Nondeg.result rubi734r103Nondeg.integrals := by
  refine linearQuad_holdsF K (atanh cx) _ (List.getElem_mem (l := rubi734r103Nondeg.conditions) (n := 1) (by decide)) ?_ ?_ ?_
  · intro env t h
    exact ⟨C.nonzero _ h.2, angleSlope C h.2⟩
  · intros; rfl
  · intros; assumption

private theorem rubi734r104Nondeg_holdsF (K : PowerCalc I P) (C : AtanhCalc I) :
    AntiderivRecHoldsF I P "x" rubi734r104Nondeg.conditions rubi734r104Nondeg.body
      rubi734r104Nondeg.result rubi734r104Nondeg.integrals := by
  refine linearQuad_holdsF K (atanh inverseCx) _ (List.getElem_mem (l := rubi734r104Nondeg.conditions) (n := 1) (by decide)) ?_ ?_ ?_
  · intro env t h
    have hn : env "c" * t ≠ 0 := ((definedInv K _ cx).mp h.1).2
    have ha : I.fnDefined .arctanh ((env "c" * t)⁻¹) := by
      simpa [inverseCx, cx, atanh, mul, pow, evalF, K.pow_neg_one] using h.2
    have hd : 1 - (env "c" * t)^2 ≠ 0 := by
      intro hz
      have hInv := C.nonzero _ ha
      apply hInv
      rw [inv_pow, ← sub_eq_zero.mp hz, inv_one, sub_self]
    exact ⟨hd, by simpa [inverseCx, cx, atanh, mul, pow, evalF, K.pow_neg_one] using
      reciprocalAngleSlope C (a := env "a") hn hd ha⟩
  · intros; rfl
  · intros; assumption

theorem rubi734r103Nondeg_holdsF_real : rubi734r103Nondeg.HoldsF .real :=
  rubi734r103Nondeg_holdsF PowerCalc.real realAtanhCalc

theorem rubi734r103Nondeg_holdsF_complex : rubi734r103Nondeg.HoldsF .complex :=
  rubi734r103Nondeg_holdsF PowerCalc.complex complexAtanhCalc

theorem rubi734r104Nondeg_holdsF_real : rubi734r104Nondeg.HoldsF .real :=
  rubi734r104Nondeg_holdsF PowerCalc.real realAtanhCalc

theorem rubi734r104Nondeg_holdsF_complex : rubi734r104Nondeg.HoldsF .complex :=
  rubi734r104Nondeg_holdsF PowerCalc.complex complexAtanhCalc

private abbrev affineNextDen :=
  mul (mul (mul (.var "b") (.var "c")) (.var "d")) (add (.var "p") (.int 1))

omit [CharZero 𝕜] in
/-- When the quadratic is proportional to the angle's derivative denominator,
raise the angle's exponent by one without splitting a variable power. -/
private theorem affinePrimitive_holdsF (K : PowerCalc I P) (U : Expr) (cs : List Cond)
    (hr : quadraticRelation ∈ cs) (hn : Cond.ne affineNextDen (.int 0) ∈ cs)
    (angle : ∀ (env : String → 𝕜) (t : 𝕜), DefinedF I P (Function.update env "x" t) U →
      1 - (env "c" * t)^2 ≠ 0 →
      HasDerivAt (fun z => env "a" + env "b" * evalF I P (Function.update env "x" z) U)
        (env "b" * env "c" / (1 - (env "c" * t)^2)) t) :
    AntiderivHoldsUnderF I P "x" cs (mul (pow (affine U) (.var "p")) (pow quadraticBase (.int (-1))))
      (mul (pow (affine U) (add (.var "p") (.int 1))) (pow affineNextDen (.int (-1)))) := by
  intro env guards t source
  have rel := (guards _ hr).2.2
  have hn := (guards _ hn).2.2
  norm_num [quadraticRelation, add, mul, pow, evalF, K.pow_two] at rel
  simp only [affineNextDen, add, mul, evalF, Int.cast_one, Int.cast_zero] at hn
  have point := source.self_of_nhds
  norm_num [quadraticBase, affine, add, mul, pow, evalF, DefinedF, K.pow_two, toIntNegOne, negOneDomain K] at point
  have hd : 1 - (env "c" * t)^2 ≠ 0 :=
    right_ne_zero_of_mul (show env "d" * (1 - (env "c" * t)^2) ≠ 0 by
      rw [← quadFactor rel]
      exact point.2)
  refine ⟨?_, ?_⟩
  · filter_upwards [source] with z hz
    norm_num [quadraticBase, affine, add, mul, pow, evalF, DefinedF, K.pow_two, toIntNegOne, negOneDomain K] at hz
    have hp := K.defined_add_one hz.1.2
    simpa [affineNextDen, affine, add, mul, pow, evalF, DefinedF, toIntNegOne, negOneDomain K, hn] using
      And.intro hz.1.1 hp
  · have hA := angle env t point.1.1 hd
    have hp := K.hasDerivAt_comp (f := fun z => env "a" + env "b" * evalF I P (Function.update env "x" z) U)
      (t := t) (K.defined_add_one point.1.2) hA
    have ans := hp.mul_const (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹
    simp [affineNextDen, affine, quadraticBase, add, mul, pow, evalF, K.pow_two, K.pow_neg_one]
    convert ans using 1
    · funext z
      simp [mul_inv_rev]
    · symm
      rw [add_sub_cancel_right, quadFactor rel]
      have hbc := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
      have hd' := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
      field_simp [hd, left_ne_zero_of_mul hbc, right_ne_zero_of_mul hbc, hd', right_ne_zero_of_mul hn]

omit [CharZero 𝕜] in
private theorem rubi734r15Nondeg_holdsF (K : PowerCalc I P) (C : AtanhCalc I) :
    AntiderivHoldsUnderF I P "x" rubi734r15Nondeg.conditions rubi734r15Nondeg.body rubi734r15Nondeg.result := by
  refine affinePrimitive_holdsF K (atanh cx) _ (List.getElem_mem (l := rubi734r15Nondeg.conditions) (n := 0) (by decide))
    (List.getElem_mem (l := rubi734r15Nondeg.conditions) (n := 2) (by decide)) ?_
  intro env t h _
  exact angleSlope C h.2

private theorem rubi734r16Nondeg_holdsF (K : PowerCalc I P) (C : AtanhCalc I) :
    AntiderivHoldsUnderF I P "x" rubi734r16Nondeg.conditions rubi734r16Nondeg.body rubi734r16Nondeg.result := by
  refine affinePrimitive_holdsF K (atanh inverseCx) _ (List.getElem_mem (l := rubi734r16Nondeg.conditions) (n := 0) (by decide))
    (List.getElem_mem (l := rubi734r16Nondeg.conditions) (n := 2) (by decide)) ?_
  intro env t h hd
  have hn : env "c" * t ≠ 0 := ((definedInv K _ cx).mp h.1).2
  have ha : I.fnDefined .arctanh ((env "c" * t)⁻¹) := by
    simpa [inverseCx, cx, atanh, mul, pow, evalF, K.pow_neg_one] using h.2
  simpa [inverseCx, cx, atanh, mul, pow, evalF, K.pow_neg_one] using reciprocalAngleSlope C (a := env "a") hn hd ha

theorem rubi734r15Nondeg_holdsF_real : rubi734r15Nondeg.HoldsF .real :=
  rubi734r15Nondeg_holdsF PowerCalc.real realAtanhCalc

theorem rubi734r15Nondeg_holdsF_complex : rubi734r15Nondeg.HoldsF .complex :=
  rubi734r15Nondeg_holdsF PowerCalc.complex complexAtanhCalc

theorem rubi734r16Nondeg_holdsF_real : rubi734r16Nondeg.HoldsF .real :=
  rubi734r16Nondeg_holdsF PowerCalc.real realAtanhCalc

theorem rubi734r16Nondeg_holdsF_complex : rubi734r16Nondeg.HoldsF .complex :=
  rubi734r16Nondeg_holdsF PowerCalc.complex complexAtanhCalc

open OSR.IntegrationNum1 (rubi734r45Nondeg rubi734r46Nondeg rubi734r47Nondeg rubi734r48Nondeg)

private abbrev quadInv := pow quadraticBase (.int (-1))
private abbrev fSquare := pow (.var "f") (.int 2)
private abbrev mMinusTwo := add (.var "m") (mul (.int (-1)) (.int 2))
private abbrev mPlusTwo := add (.var "m") (.int 2)
private abbrev mVar := Expr.var "m"
private abbrev fLowerCoef := mul fSquare (pow (.var "e") (.int (-1)))
private abbrev fLowerCoef2 := mul (mul (mul (.int (-1)) (.var "d")) fSquare) (pow (.var "e") (.int (-1)))
private abbrev fRaiseCoef := pow (.var "d") (.int (-1))
private abbrev fRaiseCoef2 := mul (mul (.int (-1)) (.var "e")) (pow (mul (.var "d") fSquare) (.int (-1)))
private abbrev anglePower (U : Expr) := pow (affine U) (.var "p")

omit [CharZero 𝕜] in
/-- Algebraic recurrences that shift only the scaled monomial and leave the
angle power untouched. The two coefficients are independent of `x`. -/
private theorem quadDenShift (K : PowerCalc I P) (W m₁ m₂ A B : Expr) (cs : List Cond)
    (shift₁ : ∀ env : String → 𝕜, DefinedF I P env (monomial mVar) → DefinedF I P env (monomial m₁))
    (shift₂ : ∀ env : String → 𝕜, DefinedF I P env (monomial mVar) → DefinedF I P env (monomial m₂))
    (coeff : ∀ (env : String → 𝕜) (t : 𝕜), (∀ c ∈ cs, CondF I P env c) →
      P.powDefined (env "f" * t) (env "m") → env "d" + env "e" * t^2 ≠ 0 →
      ∃ a b : 𝕜, (∀ (Φ : String → 𝕜 → 𝕜) (z : 𝕜),
        let ρ := recEnv env ["I1", "I2"] Φ "x" z
        DefinedF I P ρ A ∧ DefinedF I P ρ B ∧ evalF I P ρ A = a ∧ evalF I P ρ B = b) ∧
      ∀ w : 𝕜, a * (P.pow (env "f"*t) (evalF I P env m₁) * w) +
        b * (P.pow (env "f"*t) (evalF I P env m₂) * w * (env "d" + env "e"*t^2)⁻¹) =
        P.pow (env "f"*t) (env "m") * w * (env "d" + env "e"*t^2)⁻¹)
    (exponent₁ : ∀ (env : String → 𝕜) (t : 𝕜),
      evalF I P (Function.update env "x" t) m₁ = evalF I P env m₁)
    (exponent₂ : ∀ (env : String → 𝕜) (t : 𝕜),
      evalF I P (Function.update env "x" t) m₂ = evalF I P env m₂)
    :
    AntiderivRecHoldsF I P "x" cs (mul (linearWeighted mVar W) quadInv)
      (add (mul A (.var "I1")) (mul B (.var "I2")))
      [("I1", linearWeighted m₁ W), ("I2", mul (linearWeighted m₂ W) quadInv)] := by
  intro env guards t source
  have hm : P.powDefined (env "f" * t) (env "m") := by
    simpa [linearWeighted, mVar, monomial, mul, pow, DefinedF, evalF] using (source.self_of_nhds).1.1
  have hd : env "d" + env "e"*t^2 ≠ 0 := by
    simpa [quadInv, quadraticBase, mul, add, pow, DefinedF, evalF, K.pow_two, toIntNegOne, negOneDomain K]
      using (source.self_of_nhds).2
  obtain ⟨a, b, hc, value⟩ := coeff env t guards hm hd
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact source.mono fun _ h => ⟨shift₁ _ h.1.1, h.1.2⟩
    · exact source.mono fun _ h => ⟨⟨shift₂ _ h.1.1, h.1.2⟩, h.2⟩
  · exact Eventually.of_forall fun z => ⟨⟨(hc Φ z).1, trivial⟩, ⟨(hc Φ z).2.1, trivial⟩⟩
  · have h₁ := slopes _ (List.mem_cons_self ..)
    have h₂ := slopes _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have ans := (h₁.const_mul a).add (h₂.const_mul b)
    convert ans using 1
    · funext z
      simp only [add, mul, evalF, List.map_cons, List.map_nil, (hc Φ z).2.2.1, (hc Φ z).2.2.2]
      simp [recEnv]
    · simp only [linearWeighted, monomial, quadInv, quadraticBase, mVar, add, mul, pow, evalF,
        Int.cast_ofNat, Int.cast_neg, Int.cast_one, K.pow_two, K.pow_neg_one, exponent₁, exponent₂, Function.update_self,
        Function.update_of_ne (show "f" ≠ "x" by decide), Function.update_of_ne (show "d" ≠ "x" by decide),
        Function.update_of_ne (show "e" ≠ "x" by decide), Function.update_of_ne (show "m" ≠ "x" by decide)]
      exact (value _).symm

omit [CharZero 𝕜] in
private theorem quadDenLower (K : PowerCalc I P) (W : Expr) (cs : List Cond)
    (he : Cond.ne (.var "e") (.int 0) ∈ cs) :
    AntiderivRecHoldsF I P "x" cs (mul (linearWeighted mVar W) quadInv)
      (add (mul fLowerCoef (.var "I1")) (mul fLowerCoef2 (.var "I2")))
      [("I1", linearWeighted mMinusTwo W), ("I2", mul (linearWeighted mMinusTwo W) quadInv)] := by
  refine quadDenShift K W _ _ _ _ cs ?_ ?_ ?_ ?_ ?_
  · intro env h
    simp [monomial, mVar, mul, pow, DefinedF, evalF] at h
    simpa [monomial, mMinusTwo, add, mul, pow, DefinedF, evalF] using K.defined_add_neg_two h
  · intro env h
    simp [monomial, mVar, mul, pow, DefinedF, evalF] at h
    simpa [monomial, mMinusTwo, add, mul, pow, DefinedF, evalF] using K.defined_add_neg_two h
  · intro env t guards hm den
    have en : env "e" ≠ 0 := by simpa [evalF] using (guards _ he).2.2
    have hz := K.ne_zero _ _ hm
    refine ⟨env "f"^2 * (env "e")⁻¹, -(env "d") * env "f"^2 * (env "e")⁻¹, ?_, ?_⟩
    · intro Φ z
      dsimp only
      simp [fLowerCoef, fLowerCoef2, fSquare, add, mul, pow, recEnv, DefinedF, evalF,
        K.pow_two, K.pow_neg_one, toIntNegOne, negOneDomain K, en]
    · intro w
      norm_num [mMinusTwo, add, mul, evalF, K.pow_add_neg_two _ hz]
      field_simp [en, den, left_ne_zero_of_mul hz, right_ne_zero_of_mul hz]
      ring
  · intros; rfl
  · intros; rfl

omit [CharZero 𝕜] in
private theorem quadDenRaise (K : PowerCalc I P) (W : Expr) (cs : List Cond)
    (hd : Cond.ne (.var "d") (.int 0) ∈ cs) :
    AntiderivRecHoldsF I P "x" cs (mul (linearWeighted mVar W) quadInv)
      (add (mul (mul (.int 1) fRaiseCoef) (.var "I1")) (mul fRaiseCoef2 (.var "I2")))
      [("I1", linearWeighted mVar W), ("I2", mul (linearWeighted mPlusTwo W) quadInv)] := by
  refine quadDenShift K W _ _ _ _ cs (fun _ h => h) ?_ ?_ ?_ ?_
  · intro env h
    simp [monomial, mVar, mul, pow, DefinedF, evalF] at h
    simpa [monomial, mPlusTwo, add, mul, pow, DefinedF, evalF] using K.defined_add_two h
  · intro env t guards hm den
    have dn : env "d" ≠ 0 := by simpa [evalF] using (guards _ hd).2.2
    have hz := K.ne_zero _ _ hm
    have hf := left_ne_zero_of_mul hz
    refine ⟨(env "d")⁻¹, -(env "e") * (env "d" * env "f"^2)⁻¹, ?_, ?_⟩
    · intro Φ z
      dsimp only
      simp [fRaiseCoef, fRaiseCoef2, fSquare, add, mul, pow, recEnv, DefinedF, evalF,
        K.pow_two, K.pow_neg_one, toIntNegOne, negOneDomain K, dn, hf]
    · intro w
      norm_num [mVar, mPlusTwo, add, mul, evalF, K.pow_add_two _ hz]
      have d' : t^2 * env "e" + env "d" ≠ 0 := by simpa only [add_comm, mul_comm] using den
      field_simp [dn, den, hf]
      ring_nf
      field_simp [d']
      ring
  · intros; rfl
  · intros; rfl

theorem rubi734r45Nondeg_holdsF_real : rubi734r45Nondeg.HoldsF .real :=
  quadDenLower PowerCalc.real (anglePower (atanh cx)) _ (List.getElem_mem (l := rubi734r45Nondeg.conditions) (n := 2) (by decide))

theorem rubi734r45Nondeg_holdsF_complex : rubi734r45Nondeg.HoldsF .complex :=
  quadDenLower PowerCalc.complex (anglePower (atanh cx)) _ (List.getElem_mem (l := rubi734r45Nondeg.conditions) (n := 2) (by decide))

theorem rubi734r46Nondeg_holdsF_real : rubi734r46Nondeg.HoldsF .real :=
  quadDenLower PowerCalc.real (anglePower (atanh inverseCx)) _ (List.getElem_mem (l := rubi734r46Nondeg.conditions) (n := 2) (by decide))

theorem rubi734r46Nondeg_holdsF_complex : rubi734r46Nondeg.HoldsF .complex :=
  quadDenLower PowerCalc.complex (anglePower (atanh inverseCx)) _ (List.getElem_mem (l := rubi734r46Nondeg.conditions) (n := 2) (by decide))

theorem rubi734r47Nondeg_holdsF_real : rubi734r47Nondeg.HoldsF .real :=
  quadDenRaise PowerCalc.real (anglePower (atanh cx)) _ (List.getElem_mem (l := rubi734r47Nondeg.conditions) (n := 2) (by decide))

theorem rubi734r47Nondeg_holdsF_complex : rubi734r47Nondeg.HoldsF .complex :=
  quadDenRaise PowerCalc.complex (anglePower (atanh cx)) _ (List.getElem_mem (l := rubi734r47Nondeg.conditions) (n := 2) (by decide))

theorem rubi734r48Nondeg_holdsF_real : rubi734r48Nondeg.HoldsF .real :=
  quadDenRaise PowerCalc.real (anglePower (atanh inverseCx)) _ (List.getElem_mem (l := rubi734r48Nondeg.conditions) (n := 2) (by decide))

theorem rubi734r48Nondeg_holdsF_complex : rubi734r48Nondeg.HoldsF .complex :=
  quadDenRaise PowerCalc.complex (anglePower (atanh inverseCx)) _ (List.getElem_mem (l := rubi734r48Nondeg.conditions) (n := 2) (by decide))

/-- The weighted primitive shared by release cells 97 and 98. The caller
supplies the square-root derivative on the original real or complex domain. -/
private theorem rootInverseWeightSlope {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {r : 𝕜 → 𝕜} {d e t : 𝕜} (ht : t ≠ 0) (hd : d ≠ 0) (hr : r t ≠ 0)
    (sq : r t ^ 2 = d + e * t ^ 2) (slope : HasDerivAt r (e * t / r t) t) :
    HasDerivAt (fun z => -(r z / (d * z))) (t ^ 2 * r t)⁻¹ t := by
  have line : HasDerivAt (fun z => d * z) d t := by
    simpa using (hasDerivAt_id t).const_mul d
  refine ((slope.div line (mul_ne_zero hd ht)).neg).congr_deriv ?_
  field_simp [hd, ht, hr]
  linear_combination sq

/-- The product derivative for both the direct and reciprocal affine angles.
The angle-power derivative is taken only where the power extension is defined. -/
private theorem rootInverseAngleSlope {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {r A : 𝕜 → 𝕜} {b c d e p t : 𝕜} (ht : t ≠ 0) (hd : d ≠ 0) (hr : r t ≠ 0)
    (hD : 1 - (c*t)^2 ≠ 0) (he : e = -(c^2*d))
    (sq : r t ^ 2 = d + e * t ^ 2) (slope : HasDerivAt r (e * t / r t) t)
    (hA : HasDerivAt A (b*c / (1 - (c*t)^2)) t) (hP : P.powDefined (A t) p) :
    HasDerivAt (fun z => -(r z / (d*z)) * P.pow (A z) p)
      (P.pow (A t) p / (t^2*r t) - b*c*p * (P.pow (A t) (p-1) / (t*r t))) t := by
  have hW := rootInverseWeightSlope ht hd hr sq slope
  have hG := K.hasDerivAt_comp hP hA
  have sq' : r t ^ 2 = d * (1 - (c*t)^2) := by
    rw [he] at sq
    linear_combination sq
  have cancel : -(r t / (d*t)) * (b*c / (1 - (c*t)^2)) = -(b*c / (t*r t)) := by
    generalize 1 - (c*t)^2 = δ at hD sq' ⊢
    field_simp [hd, ht, hr, hD]
    linear_combination -(b*c) * sq'
  refine (hW.mul hG).congr_deriv ?_
  simp only [div_eq_mul_inv] at cancel ⊢
  linear_combination (p * P.pow (A t) (p-1)) * cancel

/-- Only the nonzero, differentiable portion of the interpreter's square-root domain. -/
private structure RootTwoCalc (I : Interp 𝕜) : Prop where
  square : ∀ u, I.rootDefined u 2 → (I.root u 2)^2 = u
  slope : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
    HasDerivAt (fun v => I.root v 2) (2 * I.root u 2)⁻¹ u

private theorem realRootTwoCalc : RootTwoCalc Interp.real where
  square _ h := Real.sq_sqrt h.2
  slope u h hn := by
    have hu : u ≠ 0 := by
      intro eq
      apply hn
      simp [Interp.real, eq]
    simpa [Interp.real, one_div] using Real.hasDerivAt_sqrt hu

private theorem complexRootTwoCalc : RootTwoCalc Interp.complex where
  square u _ := Complex.cpow_ofNat_inv_pow u 2
  slope u h hn := by
    have hs : u ∈ Complex.slitPlane := by
      rcases h.2 with hs | rfl
      · exact hs
      · exfalso
        apply hn
        exact Complex.zero_cpow (by norm_num)
    have deriv : HasDerivAt (fun v : ℂ => v ^ (2⁻¹ : ℂ))
        ((2⁻¹ : ℂ) * u ^ ((2⁻¹ : ℂ) - 1)) u := (Complex.hasStrictDerivAt_cpow_const hs).hasDerivAt
    apply deriv.congr_deriv
    rw [show (2⁻¹ : ℂ) - 1 = -(2⁻¹ : ℂ) by norm_num, Complex.cpow_neg]
    change (2⁻¹ : ℂ) * (u ^ (2⁻¹ : ℂ))⁻¹ = (2 * (u ^ (2⁻¹ : ℂ)))⁻¹
    rw [mul_inv_rev, mul_comm]

private abbrev rootQuad := Expr.app2 .root quadraticBase (.int 2)
private abbrev anglePowerPrev (U : Expr) := pow (affine U) (add (.var "p") (mul (.int (-1)) (.int 1)))
private abbrev rootInverseSource (U : Expr) :=
  mul (anglePower U) (pow (mul (pow (.var "x") (.int 2)) rootQuad) (.int (-1)))
private abbrev rootInverseResidual (U : Expr) :=
  mul (anglePowerPrev U) (pow (mul (.var "x") rootQuad) (.int (-1)))
private abbrev rootInverseResult (U : Expr) :=
  add (mul (mul (mul (.int (-1)) rootQuad) (anglePower U))
      (pow (mul (.var "d") (.var "x")) (.int (-1))))
    (mul (mul (mul (.var "b") (.var "c")) (.var "p")) (.var "I1"))

private theorem rootInverse_holdsF (K : PowerCalc I P) (R : RootTwoCalc I) (U : Expr) (cs : List Cond)
    (relMem : quadraticRelation ∈ cs)
    (angle : ∀ (env : String → 𝕜) (t : 𝕜), DefinedF I P (Function.update env "x" t) U →
      1 - (env "c" * t)^2 ≠ 0 →
      HasDerivAt (fun z => env "a" + env "b" * evalF I P (Function.update env "x" z) U)
        (env "b" * env "c" / (1 - (env "c" * t)^2)) t)
    (angleEval : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (z : 𝕜),
      evalF I P (recEnv env ["I1"] Φ "x" z) U = evalF I P (Function.update env "x" z) U)
    (angleDef : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (z : 𝕜),
      DefinedF I P (Function.update env "x" z) U → DefinedF I P (recEnv env ["I1"] Φ "x" z) U) :
    AntiderivRecHoldsF I P "x" cs (rootInverseSource U) (rootInverseResult U)
      [("I1", rootInverseResidual U)] := by
  intro env guards t source
  let Q (z : 𝕜) := env "d" + env "e" * z^2
  let s (z : 𝕜) := I.root (Q z) 2
  let A (z : 𝕜) := env "a" + env "b" * evalF I P (Function.update env "x" z) U
  have rel := (guards _ relMem).2.2
  norm_num [quadraticRelation, add, mul, pow, evalF, K.pow_two] at rel
  have he : env "e" = -(env "c"^2 * env "d") := by linear_combination rel
  have unpack (z : 𝕜) (h : DefinedF I P (Function.update env "x" z) (rootInverseSource U)) :
      (DefinedF I P (Function.update env "x" z) U ∧ P.powDefined (A z) (env "p")) ∧
      I.rootDefined (Q z) 2 ∧ z^2 * s z ≠ 0 := by
    rcases h with ⟨ha, hi⟩
    have hi := (definedInv K _ _).mp hi
    simpa [rootQuad, quadraticBase, anglePower, affine, Q, s, A, add, mul, pow,
      evalF, DefinedF, K.pow_two] using And.intro ha hi
  have point := unpack t source.self_of_nhds
  have sq := R.square _ point.2.1
  have hs := right_ne_zero_of_mul point.2.2
  have ht : t ≠ 0 := fun h => point.2.2 (by simp [h])
  have hq : Q t ≠ 0 := by rw [← sq]; exact pow_ne_zero _ hs
  have parts : env "d" * (1 - (env "c"*t)^2) ≠ 0 := (quadFactor rel) ▸ hq
  have hd := left_ne_zero_of_mul parts
  have hD := right_ne_zero_of_mul parts
  refine ⟨?_, fun Φ slopes => ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := unpack z hz
    have hp := K.defined_add_neg_one h.1.2
    have hz0 : z ≠ 0 := fun eq => h.2.2 (by simp [eq])
    refine ⟨?_, (definedInv K _ _).mpr ⟨?_, ?_⟩⟩
    · simpa [anglePowerPrev, affine, add, mul, pow, evalF, DefinedF, A] using And.intro h.1.1 hp
    · simpa [rootQuad, quadraticBase, add, mul, pow, evalF, DefinedF, K.pow_two, Q] using h.2.1
    · simpa [rootQuad, quadraticBase, add, mul, pow, evalF, K.pow_two, s, Q] using
        mul_ne_zero hz0 (right_ne_zero_of_mul h.2.2)
  · filter_upwards [source] with z hz
    have h := unpack z hz
    have ha := angleDef env Φ z h.1.1
    have hz0 : z ≠ 0 := fun eq => h.2.2 (by simp [eq])
    have ep := angleEval env Φ z
    simp only [recEnv, List.mem_singleton] at ha ep
    simp [rootInverseResult, rootQuad, quadraticBase, anglePower, affine, add, mul, pow,
      evalF, DefinedF, recEnv, K.pow_two, toIntNegOne, negOneDomain K, ha, ep,
      show P.powDefined (env "a" + env "b" * evalF I P (Function.update env "x" z) U) (env "p") from h.1.2,
      show I.rootDefined (env "d" + env "e" * z^2) 2 from h.2.1, hd, hz0]
  · have residual := slopes _ (List.mem_singleton_self _)
    norm_num [rootInverseResidual, rootQuad, quadraticBase, anglePowerPrev, affine, add, mul, pow,
      evalF, K.pow_two, K.pow_neg_one, ← sub_eq_add_neg] at residual
    have quad : HasDerivAt Q (env "e" * (2*t)) t := by
      simpa [Q] using (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have slope : HasDerivAt s (env "e" * t / s t) t := by
      refine ((R.slope _ point.2.1 hs).comp t quad).congr_deriv ?_
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have H := rootInverseAngleSlope K ht hd hs hD he sq slope (angle env t point.1.1 hD) point.1.2
    have result := H.add (residual.const_mul (env "b"*env "c"*env "p"))
    simp only [rootInverseSource, rootInverseResult, rootQuad, quadraticBase, anglePower, affine, add, mul,
      pow, evalF, K.pow_two, K.pow_neg_one, List.map_cons, List.map_nil, angleEval env Φ]
    convert result using 1
    · funext z
      have ep := angleEval env Φ z
      simp only [recEnv, List.mem_singleton] at ep
      simp [recEnv, A, s, Q, div_eq_mul_inv, ep, K.pow_two, K.pow_neg_one]
      ring
    · simp [A, s, Q, div_eq_mul_inv, K.pow_two, K.pow_neg_one, sub_eq_add_neg]

private theorem directRootInverse_holdsF (K : PowerCalc I P) (R : RootTwoCalc I) (C : AtanhCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec136.rubi734r89.conditions IntegrationRec136.rubi734r89.body
      IntegrationRec136.rubi734r89.result IntegrationRec136.rubi734r89.integrals := by
  exact rootInverse_holdsF K R (atanh cx) _ (List.getElem_mem (l := IntegrationRec136.rubi734r89.conditions) (n := 0) (by decide))
    (fun _ _ h _ => angleSlope C h.2) (fun _ _ _ => rfl) (fun _ _ _ h => h)

private theorem reciprocalRootInverse_holdsF (K : PowerCalc I P) (R : RootTwoCalc I) (C : AtanhCalc I) :
    AntiderivRecHoldsF I P "x" Lp48HyperRules.cothRootInverse.conditions Lp48HyperRules.cothRootInverse.body
      Lp48HyperRules.cothRootInverse.result Lp48HyperRules.cothRootInverse.integrals := by
  refine rootInverse_holdsF K R (atanh inverseCx) _
    (List.getElem_mem (l := Lp48HyperRules.cothRootInverse.conditions) (n := 0) (by decide)) ?_ ?_ ?_
  · intro env t h hd
    have hn : env "c" * t ≠ 0 := ((definedInv K _ cx).mp h.1).2
    have ha : I.fnDefined .arctanh ((env "c" * t)⁻¹) := by
      simpa [inverseCx, cx, atanh, mul, pow, evalF, K.pow_neg_one] using h.2
    simpa [inverseCx, cx, atanh, mul, pow, evalF, K.pow_neg_one] using reciprocalAngleSlope C (a := env "a") hn hd ha
  · intro env Φ z
    simp [inverseCx, cx, atanh, mul, pow, evalF, recEnv]
  · intro env Φ z h
    simpa [inverseCx, cx, atanh, mul, pow, DefinedF, evalF, recEnv] using h

theorem rubi734r89_holdsF_real : IntegrationRec136.rubi734r89.HoldsF .real :=
  directRootInverse_holdsF PowerCalc.real realRootTwoCalc realAtanhCalc

theorem rubi734r89_holdsF_complex : IntegrationRec136.rubi734r89.HoldsF .complex :=
  directRootInverse_holdsF PowerCalc.complex complexRootTwoCalc complexAtanhCalc

theorem cothRootInverse_holdsF_real : Lp48HyperRules.cothRootInverse.HoldsF .real :=
  reciprocalRootInverse_holdsF PowerCalc.real realRootTwoCalc realAtanhCalc

theorem cothRootInverse_holdsF_complex : Lp48HyperRules.cothRootInverse.HoldsF .complex :=
  reciprocalRootInverse_holdsF PowerCalc.complex complexRootTwoCalc complexAtanhCalc

end OSR.Rubi.Section7_3_4
