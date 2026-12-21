module

public import OSR.Calculus
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_2_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Lp54QuadraticRules
public import OSR.Toolkit.Lp55QuadraticRules
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_ordb : (∀ a, Interp.real.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
    ∀ a, Interp.real.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0 := by
  refine ⟨fun a (h : a < -2) => ⟨?_, ?_, ?_⟩, fun a (h : 2 < a) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem complex_ordb : (∀ a, Interp.complex.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
    ∀ a, Interp.complex.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.raiseRule _root_.OSR.Rubi.S1_1_2_2.rule2 _root_.OSR.Rubi.S1_1_2_2.rule3
  _root_.OSR.Toolkit.lp55QuadraticRules_affine _root_.OSR.Rubi.S1_1_2_5.rule10 _root_.OSR.Rubi.S1_1_2_5.rule31 _root_.OSR.Rubi.S1_1_2_5.rule32
  _root_.OSR.Rubi.S1_1_2_6.rule7 _root_.OSR.Rubi.S1_1_2_6.rule13 _root_.OSR.Rubi.S1_1_2_6.rule14
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The exponents ruled out by the order conditions. -/
theorem real_signs (p : ℝ) : (Interp.real.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
    (Interp.real.lt p (-1) → p + 1 ≠ 0) := by
  simp only [Interp.real]
  exact ⟨fun h => ⟨h.ne', by positivity, by positivity⟩,
    fun h h0 => by linarith⟩

theorem complex_signs (p : ℂ) :
    (Interp.complex.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (Interp.complex.lt p (-1) → p + 1 ≠ 0) := by
  simp only [Interp.complex]
  refine ⟨fun h => ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩, fun h h0 => ?_⟩ <;>
    have h1 := congrArg Complex.re h0 <;> have h2 := h.2.2 <;> simp at h1 h2 <;> linarith

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.raiseRule _root_.OSR.Rubi.S1_1_2_2.rule2 _root_.OSR.Rubi.S1_1_2_2.rule3
  _root_.OSR.Toolkit.lp55QuadraticRules_affine _root_.OSR.Rubi.S1_1_2_5.rule10 _root_.OSR.Rubi.S1_1_2_5.rule31 _root_.OSR.Rubi.S1_1_2_5.rule32
  _root_.OSR.Rubi.S1_1_2_6.rule7 _root_.OSR.Rubi.S1_1_2_6.rule13 _root_.OSR.Rubi.S1_1_2_6.rule14
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- `-1` is not a nonnegative integer. -/
theorem neg_one_neg : ¬∃ n : ℤ, intValue? (-1 : 𝕜) = some n ∧ 0 ≤ n := by
  rintro ⟨n, h, hn⟩
  have h1 : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 h).symm
  omega

theorem square_defined (x : 𝕜) (q : Prop) :
    (∃ n, intValue? (2 : 𝕜) = some n ∧ (n < 0 → ¬x = 0)) ∨ q :=
  Or.inl ⟨2, (intValue?_eq _ _).2 (by norm_num), fun h => absurd h (by norm_num)⟩

theorem real_square_pos : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x ^ 2 :=
  (continuous_pow 2).continuousAt.eventually (lt_mem_nhds (by norm_num))

theorem complex_square_pos : ∀ᶠ x in 𝓝 (1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
  (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

end

end OSR.Rubi.S1_1_2
