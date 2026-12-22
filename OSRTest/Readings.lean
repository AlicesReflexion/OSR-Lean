module

public import OSR.Heads.Comparison
public import OSR.Heads.Binomial
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

/-!
# The heads of the further readings: worked and must-fail tests

`osr1#agree`, `osr1#apart`, `osr1#above`, `osr1#differentiable`, `osr1#piecewiseLinear`
(`OSR/Heads/Comparison.lean`) and `combinat1#binomial` (`OSR/Heads/Binomial.lean`): each holds on a
plain example and fails on one that breaks what it says.
-/

namespace OSRTest.Readings

open OSR OSR.Heads Filter Topology

/-- A function defined everywhere. -/
def total (f : ℝ → ℝ) : PFun ℝ := ⟨f, fun _ => True⟩

/-- `x / x`, not defined at `0`. -/
noncomputable def quotient : PFun ℝ := ⟨fun x => x / x, fun x => x ≠ 0⟩

/-- `p` of the functions `fs` holds. -/
def Says (m : Meaning ℝ) (fs : List (PFun ℝ)) : Prop :=
  match m with
  | .predicate p => p fs []
  | _ => False

theorem agree_quotient : Says agreeMeaning [quotient, total fun _ => 1] := by
  intro v h _
  exact div_self h

/-- Must fail: `x` and `2 x` agree only at `0`. -/
theorem not_agree : ¬ Says agreeMeaning [total fun x => x, total fun x => 2 * x] := by
  intro h
  have := h 1 trivial trivial
  norm_num [total] at this

theorem apart_shift : Says apartMeaning [total fun x => x + 1, total fun x => x] := by
  intro v _ _ h
  simp [total] at h

/-- Must fail: `x` and `2 x` meet at `0`. -/
theorem not_apart : ¬ Says apartMeaning [total fun x => x, total fun x => 2 * x] := by
  intro h
  exact h 0 trivial trivial (by simp [total])

theorem above_shift : Says aboveMeaning [total fun x => x + 1, total fun x => x] := by
  intro v _ _
  exact ⟨1, one_pos, by simp [total]⟩

/-- Must fail: `x` is not above `0` for negative `x`. -/
theorem not_above : ¬ Says aboveMeaning [total fun x => x, total fun _ => 0] := by
  intro h
  obtain ⟨r, hr, e⟩ := h (-1) trivial trivial
  simp [total] at e
  linarith

theorem differentiable_sq : Says differentiableMeaning [total fun x => x ^ 2] := by
  intro v _
  exact differentiableAt_pow 2

/-- Must fail: `|x|` is defined near `0` and not differentiable there. -/
theorem not_differentiable : ¬ Says differentiableMeaning [total fun x => |x|] := by
  intro h
  exact not_differentiableAt_abs_zero (h 0 (Eventually.of_forall fun _ => trivial))

theorem piecewiseLinear_linear :
    Says piecewiseLinearMeaning [total fun x => 3 * x + 1] := by
  refine ⟨3, by norm_num, fun v _ => ?_⟩
  simpa [total] using ((hasDerivAt_id v).const_mul 3).add_const 1

/-- Must fail: a constant (RUBI asks for a derivative that is not 0). -/
theorem not_piecewiseLinear : ¬ Says piecewiseLinearMeaning [total fun _ => 1] := by
  rintro ⟨c, hc, h⟩
  exact hc ((h 0 (Eventually.of_forall fun _ => trivial)).unique (hasDerivAt_const 0 1))

/-- The value of a function head, if it is defined. -/
def Value (m : Meaning ℝ) (xs : List ℝ) (y : ℝ) : Prop :=
  match m with
  | .point f d => d xs ∧ f xs = y
  | _ => False

theorem binomial_five_two : Value binomialMeaning [5, 2] 10 := by
  refine ⟨⟨⟨5, by norm_num⟩, ⟨2, by norm_num⟩⟩, ?_⟩
  have h5 : natValue (5 : ℝ) = 5 := natValue_cast (α := ℝ) 5
  have h2 : natValue (2 : ℝ) = 2 := natValue_cast (α := ℝ) 2
  simp only [h5, h2]
  norm_num [Nat.choose]

/-- Must fail: `Binomial[1/2, 1]` has no value here. -/
theorem not_binomial_half (y : ℝ) : ¬ Value binomialMeaning [1 / 2, 1] y := by
  rintro ⟨⟨⟨m, h⟩, -⟩, -⟩
  have h2 : ((2 * m : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
  have : 2 * m = 1 := by exact_mod_cast h2
  omega

end OSRTest.Readings
