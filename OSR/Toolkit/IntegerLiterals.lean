module

public import OSR.FractionalPower.Semantics
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! Integer literals read as integers: `intValue?` over ℝ, over ℂ, and over any field, and `Interp.toInt?`. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem intValue_zero : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem intValue_one : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem intValue_two : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem intValue_three : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem intValue_four : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem iv5 : intValue? (5 : α) = some 5 := by simpa using intValue?_intCast (α := α) 5

theorem iv6 : intValue? (6 : α) = some 6 := by simpa using intValue?_intCast (α := α) 6

theorem iv7 : intValue? (7 : α) = some 7 := by simpa using intValue?_intCast (α := α) 7

theorem iv8 : intValue? (8 : α) = some 8 := by simpa using intValue?_intCast (α := α) 8

theorem iv9 : intValue? (9 : α) = some 9 := by simpa using intValue?_intCast (α := α) 9

theorem iv10 : intValue? (10 : α) = some 10 := by simpa using intValue?_intCast (α := α) 10

theorem iv11 : intValue? (11 : α) = some 11 := by simpa using intValue?_intCast (α := α) 11

theorem iv12 : intValue? (12 : α) = some 12 := by simpa using intValue?_intCast (α := α) 12

theorem intValue_neg_one : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem intValue_neg_two : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem intValue_neg_three : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem intValue_neg_four : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem intValue_neg_five : intValue? (-5 : α) = some (-5) := by simpa using intValue?_intCast (α := α) (-5)

theorem intValue_neg_six : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem intValue_neg_seven : intValue? (-7 : α) = some (-7) := by simpa using intValue?_intCast (α := α) (-7)

theorem intValue_neg_eight : intValue? (-8 : α) = some (-8) := by simpa using intValue?_intCast (α := α) (-8)

theorem intValue_neg_nine : intValue? (-9 : α) = some (-9) := by simpa using intValue?_intCast (α := α) (-9)

theorem intValue_neg_ten : intValue? (-10 : α) = some (-10) := by simpa using intValue?_intCast (α := α) (-10)

theorem intValue_neg_eleven : intValue? (-11 : α) = some (-11) := by simpa using intValue?_intCast (α := α) (-11)

theorem intValue_neg_twelve : intValue? (-12 : α) = some (-12) := by simpa using intValue?_intCast (α := α) (-12)

theorem intValue_ofNat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem intValue_neg_ofNat (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem toInt_zero (I : Interp 𝕜) : I.toInt? (0 : 𝕜) = some 0 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_one (I : Interp 𝕜) : I.toInt? (1 : 𝕜) = some 1 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_four (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some 4 :=
  (I.toInt?_eq _ _).2 (by simp)

end

section
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem exists_intValue_two_nonneg : ∃ n, intValue? (2 : α) = some n ∧ 0 ≤ n := ⟨2, intValue_two, by norm_num⟩

theorem exists_intValue_neg_one : ∃ n, intValue? (-1 : α) = some n := ⟨_, intValue_neg_one⟩

theorem exists_intValue_neg_four : ∃ n, intValue? (-4 : α) = some n := ⟨_, intValue_neg_four⟩

theorem exists_intValue_neg_six : ∃ n, intValue? (-6 : α) = some n := ⟨_, intValue_neg_six⟩

theorem exists_intValue_ofNat (n : ℕ) [n.AtLeastTwo] : ∃ k, intValue? (OfNat.ofNat n : α) = some k :=
  ⟨_, intValue_ofNat n⟩

theorem exists_intValue_neg_ofNat (n : ℕ) [n.AtLeastTwo] : ∃ k, intValue? (-(OfNat.ofNat n : α)) = some k :=
  ⟨_, intValue_neg_ofNat n⟩

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem eq_intCast_of_toInt {I : Interp 𝕜} {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) :
    v = (k : 𝕜) := (I.toInt?_eq _ _).1 h

theorem toInt_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

end

section
open OSR OSR.Calculus Filter Topology

theorem intValue_real_zero : intValue? (0:ℝ)=some 0 := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_neg_one : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_neg_two : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_two : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_neg_six : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_neg_four : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_neg_three : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_three : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_four : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_six : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_six : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_four : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_three : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_two : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_one : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_zero : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_one : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_two : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_three : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_four : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_six : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_one : intValue? (1:ℝ)=some 1 := (intValue?_eq ..).2 (by norm_num)

theorem toInt_real_two (I : Interp ℝ) : I.toInt? 2 = some 2 :=
  (I.toInt?_eq _ _).2 (by norm_num)

theorem toInt_real_neg_one (I : Interp ℝ) : I.toInt? (-1) = some (-1) :=
  (I.toInt?_eq _ _).2 (by norm_num)

theorem intValue_real_intCast (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem toInt_three (I : Interp 𝕜) : I.toInt? (3 : 𝕜) = some 3 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_neg_two (I : Interp 𝕜) : I.toInt? (-2 : 𝕜) = some (-2) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_neg_three (I : Interp 𝕜) : I.toInt? (-3 : 𝕜) = some (-3) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_neg_four (I : Interp 𝕜) : I.toInt? (-4 : 𝕜) = some (-4) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_real_zero (I : Interp ℝ) : I.toInt? (0 : ℝ) = some (0) :=
  (I.toInt?_eq _ _).2 (by simp)

end

section
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem intValue_complex_two_add_neg_one : intValue? ((2 : ℂ) + -1) = some 1 := by
  rw [show (2 : ℂ) + -1 = 1 by norm_num]; exact intValue_one

end

section
open OSR OSR.Calculus Filter Topology

theorem intValue_real_add_two (k : ℤ) : intValue? ((k:ℝ) + 2) = some (k+2) :=
  (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem intValue_real_add_neg_one (k : ℤ) : intValue? ((k:ℝ)+ -1)=some (k-1) := (intValue?_eq _ _).2 (by push_cast; ring)

theorem intValue_real_add_one (k : ℤ) : intValue? ((k:ℝ)+1)=some (k+1) := (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus Filter Topology

theorem notHalf : intValue? (2:ℝ)⁻¹=none := by
  cases h:intValue? (2:ℝ)⁻¹ with
  | none => rfl
  | some j =>
    have e := (intValue?_eq _ _).1 h
    have hz : (2:ℝ)*(j:ℝ)=1 := by linarith
    have hi : (2:ℤ)*j=1 := by exact_mod_cast hz
    omega

theorem notNegHalf : intValue? (-(2:ℝ)⁻¹)=none := by
  cases h:intValue? (-(2:ℝ)⁻¹) with
  | none => rfl
  | some j =>
    have e := (intValue?_eq _ _).1 h
    have hi : (2:ℤ)*j = -1 := by exact_mod_cast (show (2:ℝ)*(j:ℝ)= -1 by linarith)
    omega

theorem intValue_real_half_eq_none : intValue? (1/2:ℝ)=none := by simpa only [one_div] using notHalf

theorem intValue_real_neg_half_eq_none : intValue? (-(1/2:ℝ))=none := by simpa only [one_div] using notNegHalf

end

section
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400

theorem intValue_real_neg_eight : intValue? (-8 : ℝ) = some (-8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_neg_seven : intValue? (-7 : ℝ) = some (-7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_neg_five : intValue? (-5 : ℝ) = some (-5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_five : intValue? (5 : ℝ) = some (5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_seven : intValue? (7 : ℝ) = some (7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_eight : intValue? (8 : ℝ) = some (8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_real_nine : intValue? (9 : ℝ) = some (9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology

theorem complex_toInt_neg_one : Interp.complex.toInt? (-1 : ℂ) = some (-1) :=
  (Interp.complex.toInt?_eq _ _).mpr (by simp)

theorem intValue_complex_neg_fourteen : intValue? (-14 : ℂ) = some (-14 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_thirteen : intValue? (-13 : ℂ) = some (-13 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_twelve : intValue? (-12 : ℂ) = some (-12 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_eleven : intValue? (-11 : ℂ) = some (-11 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_ten : intValue? (-10 : ℂ) = some (-10 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_nine : intValue? (-9 : ℂ) = some (-9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_eight : intValue? (-8 : ℂ) = some (-8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_seven : intValue? (-7 : ℂ) = some (-7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_neg_five : intValue? (-5 : ℂ) = some (-5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_five : intValue? (5 : ℂ) = some (5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_seven : intValue? (7 : ℂ) = some (7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_eight : intValue? (8 : ℂ) = some (8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_nine : intValue? (9 : ℂ) = some (9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_ten : intValue? (10 : ℂ) = some (10 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_eleven : intValue? (11 : ℂ) = some (11 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_twelve : intValue? (12 : ℂ) = some (12 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_thirteen : intValue? (13 : ℂ) = some (13 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem intValue_complex_fourteen : intValue? (14 : ℂ) = some (14 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem intValue_complex_intCast (k : ℤ) : intValue? (k:ℂ)=some k := (intValue?_eq _ _).2 rfl

end

section
open OSR OSR.Calculus Filter Topology

theorem intValue_complex_add_one (k : ℤ) : intValue? ((k:ℂ)+1) = some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.FractionalPower

theorem odd_div_two_ne_intCast (k x : ℤ) (h : k % 2 = 1) : ¬(k / 2 : ℝ) = x := by
  intro h'
  have : k = 2 * x := by exact_mod_cast (by linarith : (k : ℝ) = 2 * x)
  omega

theorem real_toInt_halves_ne (x : ℤ) : ¬Interp.real.toInt? (1 / 2) = some x ∧
    ¬Interp.real.toInt? (3 / 2) = some x ∧
    ¬Interp.real.toInt? (5 / 2) = some x ∧
    ¬Interp.real.toInt? (7 / 2) = some x ∧
    ¬Interp.real.toInt? (-(1 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(3 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(5 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(7 / 2)) = some x := by
  simp only [Interp.real, intValue?_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := odd_div_two_ne_intCast 1 x rfl
    norm_num at h ⊢
    exact h
  · have h := odd_div_two_ne_intCast 3 x rfl
    norm_num at h ⊢
    exact h
  · have h := odd_div_two_ne_intCast 5 x rfl
    norm_num at h ⊢
    exact h
  · have h := odd_div_two_ne_intCast 7 x rfl
    norm_num at h ⊢
    exact h
  · have h := odd_div_two_ne_intCast (-1) x rfl
    norm_num at h ⊢
    exact h
  · have h := odd_div_two_ne_intCast (-3) x rfl
    norm_num at h ⊢
    exact h
  · have h := odd_div_two_ne_intCast (-5) x rfl
    norm_num at h ⊢
    exact h
  · have h := odd_div_two_ne_intCast (-7) x rfl
    norm_num at h ⊢
    exact h

theorem real_toInt_fractions_ne (x : ℤ) : ¬Interp.real.toInt? (1 / 3) = some x ∧
    ¬Interp.real.toInt? (2 / 3) = some x ∧ ¬Interp.real.toInt? (1 / 4) = some x ∧
    ¬Interp.real.toInt? (3 / 4) = some x ∧ ¬Interp.real.toInt? (5 / 4) = some x ∧
    ¬Interp.real.toInt? 3⁻¹ = some x ∧ ¬Interp.real.toInt? 4⁻¹ = some x := by
  have key : ∀ k n : ℤ, 0 < n → k % n ≠ 0 → ¬((k : ℝ) / n = x) := by
    intro k n hn hk h
    have h1 : (k : ℝ) = x * n := (div_eq_iff (by exact_mod_cast hn.ne')).1 h
    have h2 : k = x * n := by exact_mod_cast h1
    exact hk (by rw [h2, Int.mul_emod_left])
  simp only [Interp.real, intValue?_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using key 1 3 (by norm_num) (by norm_num)
  · simpa using key 2 3 (by norm_num) (by norm_num)
  · simpa using key 1 4 (by norm_num) (by norm_num)
  · simpa using key 3 4 (by norm_num) (by norm_num)
  · simpa using key 5 4 (by norm_num) (by norm_num)
  · simpa using key 1 3 (by norm_num) (by norm_num)
  · simpa using key 1 4 (by norm_num) (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology

theorem intValue_real_three_halves_eq_none : intValue? ((3:ℝ)/2)=none := by
  rcases h : intValue? ((3:ℝ)/2) with _ | k
  · rfl
  · have eq := (intValue?_eq _ _).1 h
    have e : (2:ℝ)*(k:ℝ)=3 := by linarith
    have i : (2:ℤ)*k=3 := by exact_mod_cast e
    omega

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem intValue_real_add_neg_two (k : ℤ) : intValue? ((k:ℝ)+(-2)) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

theorem intValue_real_add_neg_one_add_neg_one (k : ℤ) : intValue? ((k:ℝ)+(-1) + -1) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

theorem intValue_real_add_one_add_neg_one (k : ℤ) : intValue? ((k:ℝ)+(1) + -1) = some (k+(0)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

theorem intValue_real_add_two_add_neg_one (k : ℤ) : intValue? ((k:ℝ)+(2) + -1) = some (k+(1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

theorem intValue_real_two_add_neg_one : intValue? (2 + -1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem not_exists_toInt_three_halves [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.CondF _root_.OSR.FractionalPower.DefinedF _root_.OSR.FractionalPower.evalF _root_.OSR.FractionalPower.PowerExt.real _root_.OSR.FractionalPower.PowerExt.complex _root_.OSR.Interp.real _root_.OSR.Interp.complex Function.update

theorem intValue_two_of_field {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] :
    OSR.intValue? (2 : 𝕜) = some 2 := (OSR.intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem intValue_real_two_mul_add_one (p : ℤ) :
    intValue? (2*(p:ℝ)+1) = some (2*p+1) := (intValue?_eq _ _).2 (by push_cast; rfl)

end

section
open OSR OSR.Calculus Filter Topology

theorem intValue_real_add_neg_one_eq (k : ℤ) : intValue? ((k : ℝ) + (-1)) = some (k + (-1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three

theorem intValue_real_four_add_neg_one : intValue? (4 + -1 : ℝ) = some 3 := by norm_num

end

end OSR.Toolkit
