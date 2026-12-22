module

public import OSR.HeadSemantics
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Polynomial heads

The meanings of RUBI's polynomial helpers.  A polynomial metavariable is a
function metavariable `fn "Px" [x]` with the condition `PolyQ`: "the function
is a polynomial", so one theorem covers polynomials of every degree.

* `rubi1#PolyQ[P, x]` (predicate): `P` is defined everywhere and equal to a
  polynomial function.
* `rubi1#PolynomialQuotient[P, Q, x]`, `rubi1#PolynomialRemainder[P, Q, x]`
  (binders, applied at the point): quotient and remainder of the polynomials
  of `P` and `Q`; defined when both are polynomials and `Q ≠ 0`.
* `rubi1#Coeff[P, x, k]` (binder): the coefficient of `x^k`; defined when `P`
  is a polynomial and `k` a natural number.
* `rubi1#Expon[P, x]` (binder): the degree; defined when `P` is a nonzero
  polynomial.
-/

namespace OSR.Heads

open Polynomial

variable {α : Type} [Field α]

/-- `f` is a polynomial function: defined everywhere, equal to `p.eval`. -/
def IsPoly (f : PFun α) : Prop := ∃ p : α[X], ∀ v, f.dom v ∧ f.val v = p.eval v

/-- The values of `f` are those of a polynomial. -/
def IsPolyFn (f : α → α) : Prop := ∃ p : α[X], ∀ v, f v = p.eval v

/-- The polynomial of a polynomial function (`0` for any other function). -/
noncomputable def toPoly (f : α → α) : α[X] :=
  open Classical in if h : IsPolyFn f then h.choose else 0

/-- Over an infinite field the polynomial of a polynomial function is unique. -/
theorem toPoly_eq [Infinite α] {f : α → α} {p : α[X]} (h : ∀ v, f v = p.eval v) :
    toPoly f = p := by
  have hp : IsPolyFn f := ⟨p, h⟩
  unfold toPoly
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  apply Polynomial.funext
  intro r
  rw [← hp.choose_spec r, h r]

/-- `PolyQ[P, x]`. -/
def polyQMeaning : Meaning α :=
  .predicate fun fs _ => match fs with
    | [f] => IsPoly f
    | _ => False

/-- Where a quotient or remainder is defined. -/
def divisionDom (fs : List (PFun α)) (xs : List α) : Prop :=
  match fs, xs with
  | [f, g], [_] => IsPoly f ∧ IsPoly g ∧ toPoly g.val ≠ 0
  | _, _ => False

/-- `PolynomialQuotient[P, Q, x]` at a point. -/
noncomputable def quotientMeaning : Meaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f, g], [t] => (toPoly f / toPoly g).eval t
      | _, _ => 0)
    divisionDom

/-- `PolynomialRemainder[P, Q, x]` at a point. -/
noncomputable def remainderMeaning : Meaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f, g], [t] => (toPoly f % toPoly g).eval t
      | _, _ => 0)
    divisionDom

/-- The natural number a value equals, if any. -/
noncomputable def natValue? [CharZero α] (v : α) : Option ℕ :=
  open Classical in if h : ∃ n : ℕ, (n : α) = v then some h.choose else none

/-- `Coeff[P, x, k]`. -/
noncomputable def coeffMeaning [CharZero α] : Meaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f], [k] => match natValue? k with
        | some n => (toPoly f).coeff n
        | none => 0
      | _, _ => 0)
    (fun fs xs => match fs, xs with
      | [f], [k] => IsPoly f ∧ ∃ n : ℕ, (n : α) = k
      | _, _ => False)

/-- `Expon[P, x]`. -/
noncomputable def exponMeaning : Meaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f], [] => ((toPoly f).natDegree : α)
      | _, _ => 0)
    (fun fs xs => match fs, xs with
      | [f], [] => IsPoly f ∧ toPoly f.val ≠ 0
      | _, _ => False)

noncomputable def polyQ : HeadSem :=
  { sym := ⟨"rubi1", "PolyQ"⟩, real := some polyQMeaning, complex := some polyQMeaning }
noncomputable def polynomialQuotient : HeadSem :=
  { sym := ⟨"rubi1", "PolynomialQuotient"⟩, real := some quotientMeaning,
    complex := some quotientMeaning }
noncomputable def polynomialRemainder : HeadSem :=
  { sym := ⟨"rubi1", "PolynomialRemainder"⟩, real := some remainderMeaning,
    complex := some remainderMeaning }
noncomputable def coefficient : HeadSem :=
  { sym := ⟨"rubi1", "Coeff"⟩, real := some coeffMeaning, complex := some coeffMeaning }
noncomputable def exponent : HeadSem :=
  { sym := ⟨"rubi1", "Expon"⟩, real := some exponMeaning, complex := some exponMeaning }

end OSR.Heads
