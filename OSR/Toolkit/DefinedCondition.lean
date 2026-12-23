module

public import OSR.Toolkit.HalfPower

@[expose] public section

/-!
# Linear combinations of integrals, with conditions that a value exists

`Laws.linear` reads the conditions of a rule with `val` and `Dom`. `Laws.linear_defined` does the
same and also gives the content of the conditions `Cond.defined e`, read with `Dom`.

`Laws.opposite` and `Laws.next_half` are the two steps with exponents that the rules for
`(a + b x ^ 2 + c x ^ 4) ^ p / (d + e x ^ 2)` need.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The expressions that the conditions `Cond.defined e` name have a value. -/
def Values (I : Interp 𝕜) (P : PowerExt I) (ρ : String → 𝕜) : List Cond → Prop
  | [] => True
  | .defined e :: cs => Dom I P ρ e ∧ Values I P ρ cs
  | _ :: cs => Values I P ρ cs

theorem Laws.values (L : Laws I P) (ρ : String → 𝕜) :
    ∀ cs : List Cond, Conds I P ρ cs → Values I P ρ cs
  | [], _ => trivial
  | c :: cs, h => by
    have ih := L.values ρ cs h.2
    cases c with
    | defined e => exact ⟨(L.read ρ e).2.1 ((L.cond ρ (.defined e)).2 h.1), ih⟩
    | _ => exact ih

/-- **Linear combinations of integrals**, with conditions that a value exists. -/
theorem Laws.linear_defined (L : Laws I P) {cs : List Cond} {F G : Expr}
    {ints : List (String × Expr)} (hG : linearIn "x" (ints.map (·.1)) G = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → Values I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
        Doms I P (Function.update env "x" x) ints ∧
          Dom I P (withHoles I P (Function.update env "x" x) env ints) G ∧
            val I P (withHoles I P (Function.update env "x" x) env ints) G =
              val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F G ints :=
  L.linear hG fun env hc => h env hc (L.values env cs hc)

/-- The power with the opposite exponent. -/
theorem Laws.opposite (L : Laws I P) {u p e : 𝕜} (h : P.powDefined u p) (he : e = -p) :
    P.powDefined u e ∧ P.pow u e = (P.pow u p)⁻¹ := by
  obtain ⟨h1, h2⟩ := L.shift (-1) 0 h rfl (e := e) (by rw [he]; push_cast; ring) rfl
  exact ⟨h1, by rw [h2, zpow_neg_one, zpow_zero, mul_one]⟩

/-- Where a power with a non-integer exponent `p` has a value, so has the power `p + 1/2`. -/
theorem Laws.next_half [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) {u p : 𝕜}
    (h : P.powDefined u p) (hp : ¬∃ k : ℤ, p = k) :
    I.rootDefined u 2 ∧ I.root u 2 ≠ 0 ∧ P.powDefined u (p + 1 * 2⁻¹) ∧
      P.pow u (p + 1 * 2⁻¹) = P.pow u p * I.root u 2 := by
  have h0 := L.pow.ne_zero _ _ h
  have hr := H _ _ h hp
  obtain ⟨h1, h2⟩ := L.alg.add u p (1 * 2⁻¹) h (L.root_pow _ _ hr h0)
  exact ⟨hr, L.root_ne hr h0, h1, by rw [h2, one_mul, L.pow_half _ h0]⟩

end OSR.Toolkit
