module

public import OSR.Toolkit.RootLeaves
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.RealRule

@[expose] public section

/-!
# The substitution `y = u ^ (1/k)` for any base `u`

`antiderivSubstHoldsF_rootOf` proves `∫ F dx = κ · (∫ H dy)[y = u ^ (1/k)]`, where `k` is the
denominator of the rational value of an expression `e` and `κ` is constant near each point.  The
base `u` can be any function of `x` with a derivative that is not `0`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `Denominator[e]` -/
abbrev den (e : Expr) : Expr := .head ⟨"rubi1", "Denominator"⟩ (.args [e])

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {A : String → 𝕜} {e b : Expr} {q : ℚ} {y u : 𝕜}

theorem ReadsDenominator.den_eval (h : ReadsDenominator I) (hd : DefinedF I P A e)
    (hq : evalF I P A e = q) :
    DefinedF I P A (den e) ∧ evalF I P A (den e) = q.den := by
  obtain ⟨h₁, h₂⟩ := h [(q : 𝕜)]
  simp only [den, DefinedF, evalF, Expr.args, DefinedArgsF, evalArgsF, hq]
  exact ⟨⟨⟨hd, trivial⟩, h₂.2 ⟨q, rfl⟩⟩, by rw [h₁]; simp [Heads.ratValue?_cast]⟩

/-- A power of `b ≠ 0` with an exponent whose value is an integer. -/
theorem PowerCalc.int_power (K : PowerCalc I P) {z : ℤ} (hb : DefinedF I P A b)
    (hu : evalF I P A b = u) (hy : u ≠ 0) (hd : DefinedF I P A e) (he : evalF I P A e = z) :
    DefinedF I P A (.pow b e) ∧ evalF I P A (.pow b e) = u ^ z := by
  refine ⟨⟨hb, hd, .inr ?_⟩, ?_⟩
  · rw [he, hu]
    exact K.int_defined u z hy
  · rw [show evalF I P A (.pow b e) = P.pow _ _ from rfl, he, hu, K.pow_int]

end

/-- `∫ F dx = κ · (∫ H dy)[y = u ^ (1/k)]`, where `F = κ H(y) y'` and `y' = y u' / (k u)`, for a factor
`κ` with the derivative `0`. -/
theorem antiderivSubstHoldsF_rootOf_deriv {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {x N : String} {cs : List Cond} {F H g κe e : Expr} (K : PowerCalc I P) (A : PowerAlg I P)
    (D : ReadsDenominator I) (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ (q : ℚ) (C : 𝕜 → 𝕜),
      (∀ v, DefinedF I P (Function.update env x v) e ∧
        evalF I P (Function.update env x v) e = q) ∧
      ∀ v u, evalF I P (Function.update env x v) g = u → DefinedF I P (Function.update env x v) F →
        HasDerivAt C 0 v ∧
        (∀ E, (∀ n, n ≠ x → n ≠ N → E n = env n) → E x = v →
          DefinedF I P E κe ∧ evalF I P E κe = C v) ∧
        DefinedF I P (Function.update env x v) g ∧ P.powDefined u q ∧
        ∃ u', HasStrictDerivAt (fun v => evalF I P (Function.update env x v) g) u' v ∧ u' ≠ 0 ∧
        ∀ y : 𝕜, y ≠ 0 → y ^ q.den = u → P.pow u q = y ^ q.num → P.powDefined u (q.den : 𝕜)⁻¹ →
          y = P.pow u (q.den : 𝕜)⁻¹ → DefinedF I P (Function.update env x y) H ∧
          evalF I P (Function.update env x v) F =
            C v * (evalF I P (Function.update env x y) H * (y * u⁻¹ * u' * (q.den : 𝕜)⁻¹))) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul κe (.var N)) [(N, H)]
      [(N, .pow g (.app2 .mul (.int 1) (.pow (den e) (.int (-1)))))] := by
  refine antiderivSubstHoldsF_deriv hN fun env hc => ?_
  obtain ⟨q, C, he, h⟩ := h env hc
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  refine ⟨C, fun v => P.pow (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹, fun v hF => ?_⟩
  obtain ⟨hC, hκ, hg, hp, u', hu', h0, h⟩ := h v _ rfl hF
  obtain ⟨d, e₁⟩ := D.den_eval (he v).1 (he v).2
  have e₂ : evalF I P (Function.update env x v)
      (.app2 .mul (.int 1) (.pow (den e) (.int (-1)))) = (q.den : 𝕜)⁻¹ := by
    rw [show evalF I P (Function.update env x v)
      (.app2 .mul (.int 1) (.pow (den e) (.int (-1)))) = ((1 : ℤ) : 𝕜) *
        P.pow (evalF I P (Function.update env x v) (den e)) ((-1 : ℤ) : 𝕜) from rfl, e₁, K.pow_int]
    simp
  have hr := A.root_defined K hp
  have hy := A.ne_zero _ _ hr
  have hb : P.pow (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹ ^ q.den =
      evalF I P (Function.update env x v) g := by
    have := (A.mul_int _ _ q.den hr).2
    rw [zpow_natCast] at this
    rw [← this, Int.cast_natCast, inv_mul_cancel₀ hk, K.pow_one]
  have hq : P.pow (evalF I P (Function.update env x v) g) q =
      P.pow (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹ ^ q.num := by
    rw [← (A.mul_int _ _ q.num hr).2, Rat.cast_def]
    congr 1
    field_simp
  obtain ⟨hH, hF'⟩ := h _ hy hb hq hr rfl
  have hu := K.ne_zero _ _ hr
  have e₃ : P.pow (evalF I P (Function.update env x v) g) ((q.den : 𝕜)⁻¹ - 1) =
      P.pow (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹ *
        (evalF I P (Function.update env x v) g)⁻¹ := by
    rw [K.pow_eq (-1) hu (p := (q.den : 𝕜)⁻¹) (by push_cast; ring), zpow_neg_one]
  have hs : HasStrictDerivAt (fun v => P.pow (evalF I P (Function.update env x v) g) (q.den : 𝕜)⁻¹)
      ((q.den : 𝕜)⁻¹ * P.pow (evalF I P (Function.update env x v) g) ((q.den : 𝕜)⁻¹ - 1) * u') v :=
    HasStrictDerivAt.comp (h₂ := fun w => P.pow w (q.den : 𝕜)⁻¹) v (K.hasStrictDerivAt hr) hu'
  refine ⟨hC, ⟨⟨hg, ⟨trivial, d, trivial, .inl ⟨rfl, -1, by simp [evalF], fun _ => by
    rw [e₁]; exact hk⟩⟩, .inr (by rw [e₂]; exact hr)⟩, ?_⟩, fun E hE hx => hκ E (fun n h₁ h₂ => hE n h₁ h₂) hx, hH, _,
    hs, ?_, ?_⟩
  · rw [show evalF I P (Function.update env x v) (.pow g _) = P.pow _ _ from rfl, e₂]
  · rw [e₃]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hk) (mul_ne_zero hy (inv_ne_zero hu))) h0
  · rw [hF', e₃]
    ring

/-- `∫ F dx = κ · (∫ H dy)[y = u ^ (1/k)]`, for a constant `κ`. -/
theorem antiderivSubstHoldsF_rootOf {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {x N : String} {cs : List Cond} {F H g κe e : Expr} (K : PowerCalc I P) (A : PowerAlg I P)
    (D : ReadsDenominator I) (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ (q : ℚ) (C : 𝕜),
      (∀ v, DefinedF I P (Function.update env x v) e ∧
        evalF I P (Function.update env x v) e = q) ∧
      (∀ E, (∀ n, n ≠ x → n ≠ N → E n = env n) → DefinedF I P E κe ∧ evalF I P E κe = C) ∧
      ∀ v u, evalF I P (Function.update env x v) g = u → DefinedF I P (Function.update env x v) F →
        DefinedF I P (Function.update env x v) g ∧ P.powDefined u q ∧
        ∃ u', HasStrictDerivAt (fun v => evalF I P (Function.update env x v) g) u' v ∧ u' ≠ 0 ∧
        ∀ y : 𝕜, y ≠ 0 → y ^ q.den = u → P.pow u q = y ^ q.num → P.powDefined u (q.den : 𝕜)⁻¹ →
          y = P.pow u (q.den : 𝕜)⁻¹ → DefinedF I P (Function.update env x y) H ∧
          evalF I P (Function.update env x v) F =
            C * (evalF I P (Function.update env x y) H * (y * u⁻¹ * u' * (q.den : 𝕜)⁻¹))) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul κe (.var N)) [(N, H)]
      [(N, .pow g (.app2 .mul (.int 1) (.pow (den e) (.int (-1)))))] :=
  antiderivSubstHoldsF_rootOf_deriv K A D hN fun env hc =>
    let ⟨q, C, he, hC, h⟩ := h env hc
    ⟨q, fun _ => C, he, fun v u hu hF => ⟨hasDerivAt_const v C, fun E hE _ => hC E hE, h v u hu hF⟩⟩

section Quotient

variable {𝕜 : Type} [Field 𝕜] {a b c d e X u : 𝕜}

/-- `X = (c u - a e) / (b e - d u)` for `u = e (a + b X) / (c + d X)`. -/
theorem quotient_solve (h : c + d * X ≠ 0) (hu : e * (a + b * X) * (c + d * X)⁻¹ = u) :
    -a * e + c * u = e * (b * c - a * d) * (c + d * X)⁻¹ * X ∧
      b * e + -d * u = e * (b * c - a * d) * (c + d * X)⁻¹ := by
  have hi := mul_inv_cancel₀ h
  subst hu
  generalize (c + d * X)⁻¹ = i at *
  constructor
  · linear_combination a * e * hi
  · linear_combination -b * e * hi

end Quotient

end OSR.FractionalPower
