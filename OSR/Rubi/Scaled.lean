module

public import OSR.Calculus

@[expose] public section

/-!
# Rules whose result is a combination of residual integrals

Many Rubi rules rewrite an integrand into a combination `Σ kᵢ Hᵢ` of other
integrands, with coefficients `kᵢ` free of `x`, and leave the integrals:
`∫F = Σ kᵢ ∫Hᵢ`.  Such a rule holds as soon as, wherever `F` is defined, every
`Hᵢ` is defined and `F = Σ kᵢ Hᵢ`, and the result is defined for any values of
the residual integrals once the integrand is defined somewhere (a coefficient
may need, say, an integer exponent).  `antiderivRecHolds_scaled` proves that
once; a rule then needs only that pointwise identity and the definedness facts.
-/

namespace OSR.Rubi.Scaled

open OSR OSR.Calculus Filter Topology

section Generic

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_sum_scaled (L : List (String × Expr)) (k : String → 𝕜) (Φ : String → 𝕜 → 𝕜)
    (d : String × Expr → 𝕜) (t : 𝕜) (h : ∀ i ∈ L, HasDerivAt (Φ i.1) (d i) t) :
    HasDerivAt (fun v => (L.map fun i => k i.1 * Φ i.1 v).sum) (L.map fun i => k i.1 * d i).sum t := by
  induction L with
  | nil => simpa using hasDerivAt_const t (0 : 𝕜)
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((h a (by simp)).const_mul (k a.1)).add (ih fun i hi => h i (by simp [hi]))

/-- A recursive rule whose result is a combination `Σ kᵢ Iᵢ` of its residual
integrals, with coefficients free of `x`, holds when, given a point where the
integrand is defined, the result is defined for any values of the holes, and,
wherever the integrand is defined, every residual integrand is defined and the
integrand is the same combination of them. -/
theorem antiderivRecHolds_scaled (I : Interp 𝕜) {x : String} {cs : List Cond} {F G : Expr}
    {ints : List (String × Expr)} (k : (String → 𝕜) → String → 𝕜)
    (hG : ∀ env, (∀ c ∈ cs, c.Holds I env) → ∀ w, Defined I (Function.update env x w) F → ∀ Φ v,
      Defined I (recEnv env (ints.map (·.1)) Φ x v) G ∧
      eval I (recEnv env (ints.map (·.1)) Φ x v) G = (ints.map fun i => k env i.1 * Φ i.1 v).sum)
    (hH : ∀ env, (∀ c ∈ cs, c.Holds I env) → ∀ w, Defined I (Function.update env x w) F →
      (∀ i ∈ ints, Defined I (Function.update env x w) i.2) ∧
      eval I (Function.update env x w) F =
        (ints.map fun i => k env i.1 * eval I (Function.update env x w) i.2).sum) :
    AntiderivRecHolds I x cs F G ints := by
  intro env hc t hF
  refine ⟨fun i hi => hF.mono fun w hw => (hH env hc w hw).1 i hi, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · exact Eventually.of_forall fun v => (hG env hc t hF.self_of_nhds Φ v).1
  · have hfun : (fun v => eval I (recEnv env (ints.map (·.1)) Φ x v) G) =
        fun v => (ints.map fun i => k env i.1 * Φ i.1 v).sum :=
      funext fun v => (hG env hc t hF.self_of_nhds Φ v).2
    rw [hfun, (hH env hc t hF.self_of_nhds).2]
    exact hasDerivAt_sum_scaled ints (k env) Φ _ t hΦ

end Generic

/-! Integer literals as exponents, for `simp` in the generated proofs. -/
section Literals

variable {α : Type} [Field α] [CharZero α]

theorem iv_zero : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0
theorem iv_one : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1
theorem iv_neg_one : intValue? (-1 : α) = some (-1) := by
  simpa using intValue?_intCast (α := α) (-1)
theorem iv_ofNat (n : ℕ) [n.AtLeastTwo] : intValue? (no_index (OfNat.ofNat n : α)) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n)
theorem iv_neg_ofNat (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(no_index (OfNat.ofNat n : α))) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n))

theorem iv_cast_add (a b : ℤ) : intValue? ((a : α) + b) = some (a + b) := by
  simpa using intValue?_intCast (α := α) (a + b)
theorem iv_cast_sub (a b : ℤ) : intValue? ((a : α) - b) = some (a - b) := by
  simpa using intValue?_intCast (α := α) (a - b)
theorem iv_cast_mul (a b : ℤ) : intValue? ((a : α) * b) = some (a * b) := by
  simpa using intValue?_intCast (α := α) (a * b)
theorem iv_ofNat_mul_cast (n : ℕ) [n.AtLeastTwo] (b : ℤ) :
    intValue? ((no_index (OfNat.ofNat n : α)) * b) = some (OfNat.ofNat n * b) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n * b)
theorem iv_cast_add_one (a : ℤ) : intValue? ((a : α) + 1) = some (a + 1) := by
  simpa using intValue?_intCast (α := α) (a + 1)
theorem iv_cast_sub_one (a : ℤ) : intValue? ((a : α) - 1) = some (a - 1) := by
  simpa using intValue?_intCast (α := α) (a - 1)
end Literals

end OSR.Rubi.Scaled
