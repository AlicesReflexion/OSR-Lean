module

public import OSR.Toolkit.BinomialFractionResults

@[expose] public section

/-! # Rules whose result is a term and a finite sum

The shape of the goals of RUBI's partial fractions of `x^m / (a + b x^n)`, and the identities of
`BinomialFractionResults` with a name for the cosines. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.Heads Finset

section
variable {α : Type} [Field α] [CharZero α] {E : Ext α}

/-- A result `u + v S` with a sum `S` from `1` to `M`: its parts have a value, and the equation is
the one with the sum over `range M`. -/
theorem goal_add_sum (hS : E.Gives finiteSum.sym finiteSumMeaning) {A C : Prop} {f : α → α}
    {d : α → Prop} {u v Y e : α} (M : ℕ) (c : ℕ → α) (he : e = M) (hA : A)
    (hg : ∀ k : ℕ, d ((k : α) + 1) ∧ f ((k : α) + 1) = c k) (hC : C)
    (h : u + v * ∑ k ∈ range M, c k = Y) :
    (A ∧ (∃ v, d v) ∧ E.bindDefined finiteSum.sym [⟨f, d⟩] [1, e]) ∧ C ∧
      u + v * E.bind finiteSum.sym [f] [1, e] = Y := by
  have s := finiteSum_one hS (g := ⟨f, d⟩) M he hg
  exact ⟨⟨hA, s.1⟩, hC, (congrArg (fun z => u + v * z) s.2).trans h⟩

/-- The same for a result `u - v S`. -/
theorem goal_sub_sum (hS : E.Gives finiteSum.sym finiteSumMeaning) {A C : Prop} {f : α → α}
    {d : α → Prop} {u v Y e : α} (M : ℕ) (c : ℕ → α) (he : e = M) (hA : A)
    (hg : ∀ k : ℕ, d ((k : α) + 1) ∧ f ((k : α) + 1) = c k) (hC : C)
    (h : u + -1 * (v * ∑ k ∈ range M, c k) = Y) :
    (A ∧ (∃ v, d v) ∧ E.bindDefined finiteSum.sym [⟨f, d⟩] [1, e]) ∧ C ∧
      u + -1 * (v * E.bind finiteSum.sym [f] [1, e]) = Y := by
  have s := finiteSum_one hS (g := ⟨f, d⟩) M he hg
  exact ⟨⟨hA, s.1⟩, hC, (congrArg (fun z => u + -1 * (v * z)) s.2).trans h⟩

end

end OSR.Toolkit
