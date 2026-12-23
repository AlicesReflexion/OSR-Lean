module

public import OSR.Toolkit.GeneralRoot

@[expose] public section

/-!
# Roots of a quotient of linear terms

The rules of 1.4.1 that substitute `y = (e (a + b X) / (c + d X)) ^ (1/k)` for `X = x` or
`X = x ^ n`.  Then `X = (c y ^ k - a e) / (b e - d y ^ k)`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `e (a + b X) / (c + d X)` -/
abbrev quotientBase (X : Expr) : Expr :=
  .app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") X)))
    (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") X)) (.int (-1)))

/-- `-a e + c y ^ k` -/
abbrev quotientNum : Expr :=
  .app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))
    (.app2 .mul (.var "c") (.pow (.var "x") (den (.var "p"))))

/-- `b e - d y ^ k` -/
abbrev quotientDen : Expr :=
  .app2 .add (.app2 .mul (.var "b") (.var "e"))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (den (.var "p"))))

/-- `y ^ (k (p + 1) - 1) (-a e + c y ^ k) ^ s / (b e - d y ^ k) ^ t` -/
abbrev quotientIntegrand (s t : Expr) : Expr :=
  .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (den (.var "p"))
    (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow quotientNum s))
    (.pow (.pow quotientDen t) (.int (-1)))

/-- `k e (b c - a d)` -/
abbrev quotientFactor : Expr :=
  .app2 .mul (.app2 .mul (den (.var "p")) (.var "e"))
    (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {A : String → 𝕜} {q : ℚ} {y N M : 𝕜} {s t : Expr} {α : ℤ}

theorem quotientFactor_eval (D : ReadsDenominator I) (hq : A "p" = q) :
    DefinedF I P A quotientFactor ∧ evalF I P A quotientFactor =
      q.den * (A "e" * (A "b" * A "c" - A "a" * A "d")) := by
  obtain ⟨d, h⟩ := D.den_eval (P := P) (A := A) (e := .var "p") trivial hq
  refine ⟨⟨⟨d, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, ?_⟩
  simp only [quotientFactor, eval_mul, eval_add, eval_int, eval_var, h]
  push_cast
  ring

/-- The new integrand has a value where both linear terms are not `0`. -/
theorem quotientIntegrand_eval (K : PowerCalc I P) (D : ReadsDenominator I) (hq : A "p" = q)
    (hy : A "x" = y) (h₀ : y ≠ 0) (hN : -A "a" * A "e" + A "c" * y ^ q.den = N) (hN₀ : N ≠ 0)
    (hM : A "b" * A "e" + -A "d" * y ^ q.den = M) (hM₀ : M ≠ 0)
    (hs : DefinedF I P A s ∧ evalF I P A s = α)
    (ht : DefinedF I P A t ∧ evalF I P A t = (α + 2 : ℤ)) :
    (DefinedF I P A (.pow quotientNum s) ∧ evalF I P A quotientNum = N) ∧
    (DefinedF I P A (.pow quotientDen t) ∧ evalF I P A quotientDen = M) ∧
    DefinedF I P A (quotientIntegrand s t) ∧ evalF I P A (quotientIntegrand s t) =
      y ^ (q.num + q.den - 1) * N ^ α * (M ^ (α + 2))⁻¹ := by
  obtain ⟨d, h⟩ := D.den_eval (P := P) (A := A) (e := .var "p") trivial hq
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  obtain ⟨d₁, h₁⟩ := K.int_power (b := .var "x") (u := y) (z := q.den) trivial hy h₀ d
    (by rw [h]; simp)
  obtain ⟨d₂, h₂⟩ := K.int_power (b := .var "x") (u := y) (z := q.num + q.den - 1)
    (e := .app2 .add (.app2 .mul (den (.var "p")) (.app2 .add (.var "p") (.int 1)))
      (.app2 .mul (.int (-1)) (.int 1))) trivial hy h₀ ⟨⟨d, trivial, trivial⟩, trivial, trivial⟩ (by
      simp only [eval_mul, eval_add, eval_int, eval_var, h, hq]
      rw [Rat.cast_def]
      push_cast
      field_simp
      ring)
  have h₃ : evalF I P A quotientNum = N := by
    simp only [quotientNum, eval_mul, eval_add, eval_int, eval_var, h₁, zpow_natCast]
    rw [← hN]
    push_cast
    ring
  have h₄ : evalF I P A quotientDen = M := by
    simp only [quotientDen, eval_mul, eval_add, eval_int, eval_var, h₁, zpow_natCast]
    rw [← hM]
    push_cast
    ring
  obtain ⟨d₅, h₅⟩ := K.int_power (b := quotientNum) ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial, d₁⟩
    h₃ hN₀ hs.1 hs.2
  obtain ⟨d₆, h₆⟩ := K.int_power (b := quotientDen) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, d₁⟩
    h₄ hM₀ ht.1 ht.2
  refine ⟨⟨d₅, h₃⟩, ⟨d₆, h₄⟩, ⟨⟨d₂, d₅⟩, defined_inv _ d₆ (by rw [h₆]; exact zpow_ne_zero _ hM₀)⟩, ?_⟩
  simp only [quotientIntegrand, eval_mul, eval_inv K, h₂, h₅, h₆]

theorem int_exponent (h : CondF I P A (.int s)) : ∃ z : ℤ, evalF I P A s = z :=
  h.2.imp fun _ h => (I.toInt?_eq _ _).1 h

/-- Exponents `z - 1` and `z + 1`, where `z` is the integer value of `r`. -/
theorem exponents_eval {r : Expr} {z : ℤ} (hd : DefinedF I P A r) (hr : evalF I P A r = z) :
    (DefinedF I P A (.app2 .add r (.app2 .mul (.int (-1)) (.int 1))) ∧
      evalF I P A (.app2 .add r (.app2 .mul (.int (-1)) (.int 1))) = (z - 1 : ℤ)) ∧
    (DefinedF I P A (.app2 .add r (.int 1)) ∧
      evalF I P A (.app2 .add r (.int 1)) = (z - 1 + 2 : ℤ)) := by
  refine ⟨⟨⟨hd, trivial, trivial⟩, ?_⟩, ⟨hd, trivial⟩, ?_⟩
  all_goals
    simp only [eval_mul, eval_add, eval_int, hr]
    push_cast
    ring

/-- `r / n` for an integer `r`, where `1 / n` is the integer `z`. -/
theorem over_eval (K : PowerCalc I P) {r : Expr} {j z : ℤ} {n : String} (hn : A n ≠ 0)
    (hz : (A n)⁻¹ = z) (hd : DefinedF I P A r) (hr : evalF I P A r = j) :
    DefinedF I P A (.app2 .mul r (.pow (.var n) (.int (-1)))) ∧
      evalF I P A (.app2 .mul r (.pow (.var n) (.int (-1)))) = (j * z : ℤ) := by
  refine ⟨⟨hd, defined_inv _ trivial hn⟩, ?_⟩
  simp only [eval_mul, eval_inv K, eval_var, hr, hz]
  push_cast
  rfl

/-- The value of `x ^ n` where `1 / n` is the integer `z`. -/
theorem root_int (K : PowerCalc I P) (B : PowerAlg I P) {v n : 𝕜} {z : ℤ} (hn : n ≠ 0)
    (hz : n⁻¹ = z) (h : P.powDefined v n) : P.pow v n ^ z = v := by
  rw [← (B.mul_int v n z h).2, ← hz, mul_inv_cancel₀ hn, K.pow_one]

/-- `X ^ (j / n - 1) X' / n = x ^ (j - 1)` for `X = x ^ n`. -/
theorem root_int_carry (K : PowerCalc I P) (B : PowerAlg I P) {v n : 𝕜} {j z : ℤ} (hn : n ≠ 0)
    (hz : n⁻¹ = z) (h : P.powDefined v n) :
    P.pow v n ^ (j * z - 1) * (n * P.pow v (n - 1)) * n⁻¹ = v ^ (j - 1) := by
  have hv := K.ne_zero _ _ h
  rw [K.pow_eq (q := n - 1) (-1) hv (p := n) (by push_cast; ring), mul_comm j, zpow_sub_one₀ (B.ne_zero _ _ h),
    zpow_mul, root_int K B hn hz h, zpow_sub_one₀ hv, zpow_neg_one]
  have := B.ne_zero _ _ h
  field_simp

/-- `x = N ^ (1/n) / M ^ (1/n)`. -/
theorem quotient_var (K : PowerCalc I P) (B : PowerAlg I P) {v : 𝕜} {z : ℤ} {n : String}
    (hn : A n ≠ 0) (hz : (A n)⁻¹ = z) (h : P.powDefined v (A n)) (hM : M ≠ 0) (N₁ M₁ : Expr)
    (hN : DefinedF I P A N₁ ∧ evalF I P A N₁ = M * P.pow v (A n))
    (hM₁ : DefinedF I P A M₁ ∧ evalF I P A M₁ = M) :
    DefinedF I P A (.app2 .mul
      (.pow N₁ (.app2 .mul (.int 1) (.pow (.var n) (.int (-1)))))
      (.pow M₁ (.app2 .mul (.int (-1)) (.pow (.var n) (.int (-1)))))) ∧
    evalF I P A (.app2 .mul
      (.pow N₁ (.app2 .mul (.int 1) (.pow (.var n) (.int (-1)))))
      (.pow M₁ (.app2 .mul (.int (-1)) (.pow (.var n) (.int (-1)))))) = v := by
  obtain ⟨d₁, e₁⟩ := over_eval K (r := .int 1) (j := 1) hn hz trivial rfl
  obtain ⟨d₂, e₂⟩ := over_eval K (r := .int (-1)) (j := -1) hn hz trivial rfl
  obtain ⟨d₃, e₃⟩ := K.int_power hN.1 hN.2 (mul_ne_zero hM (B.ne_zero _ _ h)) d₁ e₁
  obtain ⟨d₄, e₄⟩ := K.int_power hM₁.1 hM₁.2 hM d₂ e₂
  refine ⟨⟨d₃, d₄⟩, ?_⟩
  rw [eval_mul, e₃, e₄, one_mul, neg_one_mul, mul_zpow, root_int K B hn hz h, zpow_neg]
  have := zpow_ne_zero z hM
  field_simp

omit [CharZero 𝕜] in
theorem quotient_deriv {X : 𝕜 → 𝕜} {X' v a b c d e : 𝕜} (hX : HasStrictDerivAt X X' v)
    (h : c + d * X v ≠ 0) :
    HasStrictDerivAt (fun v => e * (a + b * X v) * (c + d * X v)⁻¹)
      (e * (b * c - a * d) * (c + d * X v)⁻¹ ^ 2 * X') v := by
  have h₁ : HasStrictDerivAt (fun v => (c + d * X v)⁻¹) _ v :=
    (hasStrictDerivAt_inv h).comp v ((hX.const_mul d).const_add c)
  refine ((((hX.const_mul b).const_add a).const_mul e).mul h₁).congr_deriv ?_
  field_simp
  ring

theorem quotient_carry {k u i E X X' κ : 𝕜} {n d : ℤ} (hk : k ≠ 0) (hy : y ≠ 0) (hu : y ^ d = u)
    (hi : i ≠ 0) (hE : E ≠ 0) (hX : X ≠ 0) :
    y ^ n * (X ^ α * X' * κ) = k * E * κ * (y ^ (n + d - 1) * (E * i * X) ^ α *
      ((E * i) ^ (α + 2))⁻¹ * (y * u⁻¹ * (E * i ^ 2 * X') * k⁻¹)) := by
  have h₁ : E * i ≠ 0 := mul_ne_zero hE hi
  subst hu
  rw [zpow_sub_one₀ hy, zpow_add₀ hy, mul_zpow (E * i), zpow_add₀ h₁]
  have h₂ := zpow_ne_zero α h₁
  have h₃ := zpow_ne_zero d hy
  generalize (E * i) ^ α = Z at *
  rw [show ((E * i) ^ (2 : ℤ)) = (E * i) ^ 2 from zpow_ofNat _ _]
  field_simp

end


/-- The rules for a root of `e (a + b X) / (c + d X)`. -/
theorem antiderivSubstHoldsF_quotient {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {cs : List Cond} {F H X κe : Expr} (K : PowerCalc I P) (A : PowerAlg I P)
    (D : ReadsDenominator I)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ (q : ℚ) (κ : 𝕜),
      env "p" = q ∧ env "e" ≠ 0 ∧ env "b" * env "c" - env "a" * env "d" ≠ 0 ∧
      (∀ E, (∀ n, n ≠ "x" → n ≠ "I1" → E n = env n) → DefinedF I P E κe ∧ evalF I P E κe =
        q.den * (env "e" * (env "b" * env "c" - env "a" * env "d")) * κ) ∧
      ∀ v, DefinedF I P (Function.update env "x" v) F →
        DefinedF I P (Function.update env "x" v) (.pow (quotientBase X) (.var "p")) ∧
        ∃ X₀ X', evalF I P (Function.update env "x" v) X = X₀ ∧ X₀ ≠ 0 ∧
        HasStrictDerivAt (fun v => evalF I P (Function.update env "x" v) X) X' v ∧ X' ≠ 0 ∧
        ∀ A' : String → 𝕜, (∀ n, n ≠ "x" → A' n = env n) → ∀ M : 𝕜, M ≠ 0 →
          (∀ (α : ℤ) s t, DefinedF I P A' s ∧ evalF I P A' s = α →
            DefinedF I P A' t ∧ evalF I P A' t = (α + 2 : ℤ) →
            (DefinedF I P A' (.pow quotientNum s) ∧ evalF I P A' quotientNum = M * X₀) ∧
            (DefinedF I P A' (.pow quotientDen t) ∧ evalF I P A' quotientDen = M) ∧
            DefinedF I P A' (quotientIntegrand s t)) →
          ∃ (α : ℤ) (s t : Expr) (R : 𝕜), (DefinedF I P A' s ∧ evalF I P A' s = α) ∧
            (DefinedF I P A' t ∧ evalF I P A' t = (α + 2 : ℤ)) ∧ DefinedF I P A' H ∧
            evalF I P A' H = evalF I P A' (quotientIntegrand s t) * R ∧
            evalF I P (Function.update env "x" v) F =
              evalF I P (Function.update env "x" v) (.pow (quotientBase X) (.var "p")) *
                (X₀ ^ α * X' * κ * R)) :
    AntiderivSubstHoldsF I P "x" cs F (.app2 .mul κe (.var "I1")) [("I1", H)]
      [("I1", .pow (quotientBase X) (.app2 .mul (.int 1) (.pow (den (.var "p")) (.int (-1)))))] := by
  refine antiderivSubstHoldsF_rootOf K A D (by decide) fun env hc => ?_
  obtain ⟨q, κ, hq, he, hE, hκ, h⟩ := h env hc
  refine ⟨q, _, fun v => ⟨trivial, by rw [← hq]; exact Function.update_of_ne (by decide) _ _⟩, hκ,
    fun v u hu hF => ?_⟩
  obtain ⟨⟨dg, -, dp⟩, X₀, X', hX, hX₀, hd, hX', h⟩ := h v hF
  have hv : ∀ w, evalF I P (Function.update env "x" w) (quotientBase X) =
      env "e" * (env "a" + env "b" * evalF I P (Function.update env "x" w) X) *
        (env "c" + env "d" * evalF I P (Function.update env "x" w) X)⁻¹ := fun w => by
    simp only [quotientBase, eval_mul, eval_add, eval_inv K, eval_var]
    simp only [Function.update_of_ne (show "e" ≠ "x" by decide), Function.update_of_ne (show "a" ≠ "x" by decide), Function.update_of_ne (show "b" ≠ "x" by decide), Function.update_of_ne (show "c" ≠ "x" by decide), Function.update_of_ne (show "d" ≠ "x" by decide)]
  have hp : evalF I P (Function.update env "x" v) (.var "p") = q := by
    rw [← hq]; exact Function.update_of_ne (by decide) _ _
  have dp := dp.resolve_left (by simp [Expr.closed])
  rw [hu, hp] at dp
  have hu₀ := K.ne_zero _ _ dp
  have hi : (env "c" + env "d" * X₀)⁻¹ ≠ 0 := fun h0 => hu₀ (by
    rw [← hu, hv, hX, h0, mul_zero])
  have hi' := (fun h0 => hi (by rw [h0, inv_zero]) : env "c" + env "d" * X₀ ≠ 0)
  have hu₁ : env "e" * (env "a" + env "b" * X₀) * (env "c" + env "d" * X₀)⁻¹ = u := by
    rw [← hu, hv, hX]
  obtain ⟨h₁, h₂⟩ := quotient_solve hi' hu₁
  have hE' := mul_ne_zero he hE
  refine ⟨dg, dp, env "e" * (env "b" * env "c" - env "a" * env "d") *
    (env "c" + env "d" * X₀)⁻¹ ^ 2 * X', ?_, mul_ne_zero (mul_ne_zero hE' (pow_ne_zero 2 hi)) hX',
    fun y hy hyu hpq _ _ => ?_⟩
  · simp only [hv]
    exact (quotient_deriv hd (by rwa [hX])).congr_deriv (by rw [hX])
  have hA : ∀ n, n ≠ "x" → Function.update env "x" y n = env n := fun n hn =>
    Function.update_of_ne hn _ _
  have hint := fun (α : ℤ) s t => quotientIntegrand_eval (α := α) (s := s) (t := t) (y := y) (q := q) K D
    ((hA "p" (by decide)).trans hq) (Function.update_self _ _ _) hy
    (by rw [hA "a" (by decide), hA "e" (by decide), hA "c" (by decide), hyu]; exact h₁)
    (mul_ne_zero (mul_ne_zero hE' hi) hX₀)
    (by rw [hA "b" (by decide), hA "e" (by decide), hA "d" (by decide), hyu]; exact h₂)
    (mul_ne_zero hE' hi)
  obtain ⟨α, s, t, R, hs, ht, dH, eH, eF⟩ := h _ hA _ (mul_ne_zero hE' hi) fun α s t hs ht =>
    ⟨(hint α s t hs ht).1, (hint α s t hs ht).2.1, (hint α s t hs ht).2.2.1⟩
  refine ⟨dH, ?_⟩
  rw [eF, eH, (hint α s t hs ht).2.2.2,
    show evalF I P (Function.update env "x" v) (.pow (quotientBase X) (.var "p")) = P.pow _ _ from rfl,
    hu, hp, hpq]
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have := quotient_carry (α := α) (n := q.num) (d := q.den) (X' := X') (κ := κ) hk hy
    ((zpow_natCast _ _).trans hyu) hi hE' hX₀
  linear_combination R * this

end OSR.FractionalPower
