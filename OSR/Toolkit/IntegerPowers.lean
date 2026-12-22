module

public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! Integer powers at a base that may be zero: shifts of the exponent on the domain of both sides. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

theorem intCast_mul_zpow_sub_one_mul (z : ℝ) (m : ℤ) :
    (m:ℝ)*z^(m-1)*z = m*z^m := by
  by_cases hz : z = 0
  · subst z
    by_cases hm : m = 0 <;> simp [hm, zero_zpow_eq]
  · have h := zpow_add_one₀ hz (m-1)
    rw [show m-1+1=m by omega] at h
    linear_combination -(m:ℝ)*h

theorem complex_zpow_add_one_of {z : ℂ} {k : ℤ} (h : k < 0 → z ≠ 0) :
    z^(k+1) = z^k*z := by
  by_cases hz : z = 0
  · have hk : 0 ≤ k := by by_contra! hn; exact h hn hz
    lift k to ℕ using hk
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ]
  · exact zpow_add_one₀ hz k

end

end OSR.Toolkit

namespace OSR.Lp41ShiftedPower

section
open Filter Topology
variable {K : Type*} [NontriviallyNormedField K]

theorem next (a : K) (j : ℤ) (defined : j < 0 → a ≠ 0) : a^(j+1) = a^j*a := by
  by_cases ha : a=0
  · have hj : 0≤j := by by_contra! h; exact defined h ha
    lift j to ℕ using hj with k
    change a ^ ((k+1:ℕ):ℤ) = a^(k:ℤ)*a
    rw [zpow_natCast,zpow_natCast,pow_succ]
  · rw [zpow_add₀ ha]; simp

end

end OSR.Lp41ShiftedPower

namespace OSR.Toolkit

section
open OSR Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem zpow_add_one_of (A : 𝕜) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

end

section
open OSR Filter Topology
open Lean.Parser.Tactic

theorem zpow_eq_zpow_sub_one_mul (x : ℝ) (j : ℤ) (hj : 0<j) : x^j=x^(j-1)*x := by
  by_cases hx : x=0
  · simp [hx,zero_zpow j hj.ne']
  · rw [← zpow_add_one₀ hx]; simp

end

section
open OSR Filter Topology

theorem real_zpow_succ_of_nonneg (A : ℝ) (k : ℤ) (h : 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  lift k to ℕ using h
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast, pow_succ]

theorem real_zpow_succ_of (A : ℝ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

end

section
open OSR Filter Topology
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K]

theorem zpow_add_two_of_defined (v:K) (m:ℤ) (h:m<0 → v≠0) : v^(m+2) = v^m*v^2 := by
  rw [show m+2=(m+1)+1 by omega, Lp41ShiftedPower.next _ _ (fun hh=>h (by omega)), Lp41ShiftedPower.next _ _ h]
  ring

theorem zpow_eq_zpow_add_neg_two_mul (v:K) (m:ℤ) (h : 2 ≤ m) : v^m = v^(m+ -2)*v^2 := by
  simpa only [show (m+ -2)+2=m by omega] using (zpow_add_two_of_defined v (m+ -2) (fun hn=> by omega))

theorem zpow_eq_zpow_add_neg_one_mul (v:K) (m:ℤ) (h : 0 < m) : v^m = v^(m+ -1)*v := by
  simpa only [show (m+ -1)+1=m by omega] using (Lp41ShiftedPower.next v (m+ -1) (fun hn=>by omega))

end

section
open OSR Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- On the intersection of the two power domains, including zero. -/
theorem zpow_add_of_defined (x : 𝕜) (m n : ℤ) (hm : m < 0 → x ≠ 0) (hn : n < 0 → x ≠ 0) :
    x ^ (m+n) = x^m * x^n := by
  by_cases h : x = 0
  · lift m to ℕ using (show 0 ≤ m by exact le_of_not_gt fun l => hm l h)
    lift n to ℕ using (show 0 ≤ n by exact le_of_not_gt fun l => hn l h)
    rw [← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, _root_.pow_add]
  · exact zpow_add₀ h m n

end

section
open OSR Filter Topology

theorem real_zpow_add_natCast (A : ℝ) (j : ℤ) (n : ℕ) (h : 0 ≤ j) :
    A ^ (j + n) = A ^ j * A ^ n := by
  lift j to ℕ using h
  rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
    pow_add]

theorem real_zpow_add_one_of {x : ℝ} {m : ℤ} (h : m < 0 → x ≠ 0) :
    x ^ (m + 1) = x ^ m * x := by
  by_cases hx : x = 0
  · have hm : 0 ≤ m := by by_contra! hn; exact h hn hx
    lift m to ℕ using hm
    rw [show (m : ℤ) + 1 = ((m+1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ]
  · exact zpow_add_one₀ hx m

/-- Polynomial identity obtained by differentiating the candidate result. -/
theorem rubi1134r15_coefficient {K : Type} [CommRing K]
    (a1 a2 b1 b2 c d m k p x : K)
    (hcross : a2 * b1 + a1 * b2 = 0)
    (hcoef : a1 * a2 * d * (m + 1) -
      b1 * b2 * c * (m + 2 * k * (p + 1) + 1) = 0) :
    c * ((m + 1) * (a1 + b1 * x) * (a2 + b2 * x) +
      (p + 1) * k * x * (b1 * (a2 + b2 * x) + b2 * (a1 + b1 * x))) =
      a1 * a2 * (m + 1) * (c + d * x ^ 2) := by
  linear_combination (c * x * (m + 1 + k * (p + 1))) * hcross - x ^ 2 * hcoef

end

section
open OSR Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem zpow_two_mul_eq_mul_self (a : K) (k : ℤ) (h : a ≠ 0 ∨ 0 ≤ k) :
    a ^ (2 * k) = a ^ k * a ^ k := by
  rw [show 2 * k = k + k by omega]
  rcases h with h | h
  · exact zpow_add₀ h _ _
  · lift k to ℕ using h
    norm_cast
    exact _root_.pow_add a k k

end

section
open OSR Filter Topology

theorem zpow_add_natCast_of_nonneg {𝕜 : Type} [Field 𝕜] (A : 𝕜) (j : ℤ) (n : ℕ) (h : 0 ≤ j) :
    A ^ (j + n) = A ^ j * A ^ n := by
  lift j to ℕ using h
  rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
    _root_.pow_add]

theorem zpow_add_natCast_of {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      _root_.pow_add]

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR Filter Topology

theorem zpow_three_mul_eq_cube (x : 𝕜) (n : ℤ) : x^(3*n) = (x^n)^3 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

end

section
open OSR

theorem real_zpow_two_mul (t : ℝ) (n : ℤ) : t ^ (2*n) = (t^n)^2 := by
  rw [mul_comm (2:ℤ),zpow_mul]
  norm_num

end

section
open OSR Filter Topology

theorem hasDerivAt_const_mul_zpow {c t : ℝ} (n : ℤ) (dn : n<0 → t≠0) :
    HasDerivAt (fun z => c*z^n) (c*((n:ℝ)*t^(n-1))) t :=
  (hasDerivAt_zpow n t (by by_cases ne:t=0; exact Or.inr (by by_contra! h; exact dn h ne); exact Or.inl ne)).const_mul c

theorem hasDerivAt_affine_comp_zpow {f : ℝ → ℝ} {D t : ℝ} (a b : ℝ) (p : ℤ) (hp : 0 < p)
    (df : HasDerivAt f D t) :
    HasDerivAt (fun w => (a+b*f w)^p) (((p:ℝ)*(a+b*f t)^(p-1))*(b*D)) t :=
  (hasDerivAt_zpow p _ (Or.inr (by omega))).comp t ((df.const_mul b).const_add a)

theorem zpow_add_natCast_of_divisionRing {K : Type} [DivisionRing K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      _root_.pow_add]

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR Filter Topology

theorem zpow_two_mul_eq_sq (x : 𝕜) (n : ℤ) : x^(2*n) = (x^n)^2 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

end

section
open OSR Filter Topology

theorem zpow_mul_zpow_of {K : Type} [Field K] (X : K) (j k : ℤ) (h : X ≠ 0 ∨ (0 ≤ j ∧ 0 ≤ k)) :
    X ^ j * X ^ k = X ^ (j + k) := by
  rcases h with h | ⟨hj, hk⟩
  · rw [zpow_add₀ h]
  · lift j to ℕ using hj
    lift k to ℕ using hk
    rw [show ((j : ℤ) + k) = ((j + k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      zpow_natCast, pow_add]

theorem real_zpow_add_natCast_of_defined (w : ℝ) (j : ℤ) (k : ℕ) (defined : j < 0 → w ≠ 0) :
    w^(j+(k:ℤ)) = w^j*w^k := by
  by_cases h : w = 0
  · have hj : 0 ≤ j := by by_contra! hneg; exact defined hneg h
    lift j to ℕ using hj with j
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast,pow_add]
  · rw [zpow_add₀ h, zpow_natCast]

end

section
open OSR Filter Topology
open Lean.Parser.Tactic

theorem real_zpow_two_mul_add_one (r : ℝ) (p : ℤ) (hr : r≠0) : r^(2*p+1) = (r^2)^p*r := by
  rw [zpow_add_one₀ hr, zpow_mul, zpow_ofNat]

end

end OSR.Toolkit
