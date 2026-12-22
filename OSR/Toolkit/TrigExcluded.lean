module

public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.TrigUnknown

@[expose] public section

/-!
# An unknown function of sin, cos, or cosh, away from the zeros of the derivative

Over ℝ, `∫ U[sin φ] cos φ dx = κ (∫ U[δ y] dy)[y = sin φ / δ]` can fail where `cos φ = 0`: there
`U` may be defined on the values of the sine alone, and then `U[δ y]` is not defined around
`y = ±1 / δ`.  The rules of this form leave out the zeros of the derivative `C(φ)` of `T(φ)`
(`CRule.excluded`).  `away_unknown_one` and `away_unknown` prove both parts of such a statement:
the points are isolated, and the rule holds away from them.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x N U : String}
  {cs : List Cond} {F F' G φ δe κe W Q e : Expr} {es : List Expr}
  {ints subs : List (String × Expr)}

/-- The statement depends on the integrand through its values and where it is defined. -/
theorem antiderivSubstHoldsF_congr (hd : ∀ E, DefinedF I P E F ↔ DefinedF I P E F')
    (hv : ∀ E, evalF I P E F = evalF I P E F') (h : AntiderivSubstHoldsF I P x cs F G ints subs) :
    AntiderivSubstHoldsF I P x cs F' G ints subs := by
  simpa only [AntiderivSubstHoldsF, hd, hv] using h

theorem antiderivSubstHoldsF_away_mul
    (h : AntiderivSubstHoldsF I P x cs (.app2 .mul F (away W es)) G ints subs) :
    AntiderivSubstHoldsF I P x cs (away (.app2 .mul F W) es) G ints subs := by
  refine antiderivSubstHoldsF_congr (fun E => ?_) (fun E => ?_) h
  · simp only [DefinedF, definedF_away, and_assoc]
  · rw [evalF_away, show evalF I P E (.app2 .mul F (away W es)) =
      evalF I P E F * evalF I P E (away W es) from rfl, evalF_away]
    rfl

/-- The zeros of `C(a + k x)` are isolated, if `C' = μ T` and `T ≠ 0` where `C = 0`. -/
theorem excludedIsolatedF_cofactor {o₁ : Op1} {T C : 𝕜 → 𝕜} {μ α β : 𝕜}
    (S : FirstOrder C T μ α β) (h0 : ∀ u, C u = 0 → T u ≠ 0)
    (hC : ∀ E e, evalF I P E (.app1 o₁ e) = C (evalF I P E e))
    (hD : ∀ E e, DefinedF I P E e → DefinedF I P E (.app1 o₁ e))
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ a k δ κ : 𝕜,
      Frame I P env x N φ δe κe a k δ κ) : ExcludedIsolatedF I P x cs F [.app1 o₁ φ] := by
  intro env hcs t _ e he
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨a, k, δ, κ, fr⟩ := h env hcs
  have hl := (hasStrictDerivAt_affine a k t).hasDerivAt
  have := eventually_ne_zero_of_hasDerivAt ((S.deriv (a + k * t)).hasDerivAt.comp t hl) fun h =>
    mul_ne_zero (mul_ne_zero S.σ_ne (h0 _ h)) fr.k_ne
  refine this.mono fun v hv => ⟨hD _ _ (fr.arg _ (.update v)).1, ?_⟩
  rw [hC, (fr.arg _ (.update v)).2, Function.update_self]
  exact hv

variable {o o₁ : Op1} {T C : 𝕜 → 𝕜} {σ μ α β α' β' : 𝕜}

/-- `∫ U[T(φ)] W dx = κ · (∫ U[δ y] dy)[y = T(φ) / δ]`, away from the zeros of `C(φ)`. -/
theorem away_unknown_one (K : PowerCalc I P) (S : FirstOrder C T μ α β)
    (h0 : ∀ u, C u = 0 → T u ≠ 0) (hT : ∀ E e, evalF I P E (.app1 o e) = T (evalF I P E e))
    (hC : ∀ E e, evalF I P E (.app1 o₁ e) = C (evalF I P E e))
    (hD : ∀ E e, DefinedF I P E e → DefinedF I P E (.app1 o₁ e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ a k δ κ : 𝕜,
      Frame I P env x N φ δe κe a k δ κ ∧
        Step I P env x φ o T a k δ κ (away W [.app1 o₁ φ]) (.int 1)) :
    ExcludedIsolatedF I P x cs (.app2 .mul (.fn U (.args [.app1 o φ])) W) [.app1 o₁ φ] ∧
      AntiderivSubstHoldsF I P x cs
        (away (.app2 .mul (.fn U (.args [.app1 o φ])) W) [.app1 o₁ φ])
        (.app2 .mul κe (.var N)) [(N, .fn U (.args [.app2 .mul δe (.var x)]))]
        [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] :=
  ⟨excludedIsolatedF_cofactor S h0 hC hD fun env hcs =>
      let ⟨a, k, δ, κ, fr, _⟩ := h env hcs
      ⟨a, k, δ, κ, fr⟩,
    antiderivSubstHoldsF_away_mul (antiderivSubstHoldsF_unknown_one K hT hNx h)⟩

/-- `∫ U[T(φ)] W dx = κ · (∫ Q U[δ y] dy)[y = T(φ) / δ]`, away from the zeros of `C(φ)`. -/
theorem away_unknown (K : PowerCalc I P) (S : FirstOrder C T μ α β)
    (h0 : ∀ u, C u = 0 → T u ≠ 0) (hT : ∀ E e, evalF I P E (.app1 o e) = T (evalF I P E e))
    (hC : ∀ E e, evalF I P E (.app1 o₁ e) = C (evalF I P E e))
    (hD : ∀ E e, DefinedF I P E e → DefinedF I P E (.app1 o₁ e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ a k δ κ : 𝕜,
      Frame I P env x N φ δe κe a k δ κ ∧
        Step I P env x φ o T a k δ κ (away W [.app1 o₁ φ]) Q) :
    ExcludedIsolatedF I P x cs (.app2 .mul (.fn U (.args [.app1 o φ])) W) [.app1 o₁ φ] ∧
      AntiderivSubstHoldsF I P x cs
        (away (.app2 .mul (.fn U (.args [.app1 o φ])) W) [.app1 o₁ φ])
        (.app2 .mul κe (.var N))
        [(N, .app2 .mul Q (.fn U (.args [.app2 .mul δe (.var x)])))]
        [(N, .app2 .mul (.app1 o φ) (.pow δe (.int (-1))))] :=
  ⟨excludedIsolatedF_cofactor S h0 hC hD fun env hcs =>
      let ⟨a, k, δ, κ, fr, _⟩ := h env hcs
      ⟨a, k, δ, κ, fr⟩,
    antiderivSubstHoldsF_away_mul (antiderivSubstHoldsF_unknown K hT hNx h)⟩

section Steps

variable {env : String → 𝕜} {a k δ κ : 𝕜} (fr : Frame I P env x N φ δe κe a k δ κ)
include fr

/-- `W = C(φ)`, away from its zeros. -/
theorem Frame.away_cofactor (S : FirstOrder T C σ α β)
    (hC : ∀ E e, evalF I P E (.app1 o₁ e) = C (evalF I P E e)) (hκ : κ * σ * k = δ) :
    Step I P env x φ o T a k δ κ (away (.app1 o₁ φ) [.app1 o₁ φ]) (.int 1) :=
  fr.step_cofactor_of S (fun E h => by
    have h := ((definedF_away I P E _ _).1 h).2 _ (List.mem_singleton_self _)
    rw [hC] at h
    exact ⟨S.open_of_ne h.2, by rw [evalF_away, hC]⟩) hκ

/-- `W = C(φ) / T(φ)`, away from the zeros of `C(φ)`. -/
theorem Frame.away_ratio {o₂ : Op1} (K : PowerCalc I P) (S : FirstOrder T C σ α β)
    (hC : ∀ E e, evalF I P E (.app1 o₁ e) = C (evalF I P E e))
    (hG : ∀ E e, DefinedF I P E (.app1 o₂ e) →
      T (evalF I P E e) ≠ 0 ∧ evalF I P E (.app1 o₂ e) = C (evalF I P E e) * (T (evalF I P E e))⁻¹)
    (hκ : κ * σ * k = 1) :
    Step I P env x φ o T a k δ κ (away (.app1 o₂ φ) [.app1 o₁ φ])
      (.app2 .mul (.int 1) (.pow (.var x) (.int (-1)))) :=
  fr.step_ratio_of K S (fun E h => by
    obtain ⟨h₁, h₂⟩ := (definedF_away I P E _ _).1 h
    have h₂ := h₂ _ (List.mem_singleton_self _)
    rw [hC] at h₂
    refine ⟨S.open_of_ne h₂.2, ?_⟩
    rw [evalF_away]
    exact hG _ _ h₁) hκ

end Steps

/-! ### Where the derivative is 0, the function is not -/

theorem FunCalc.sin_ne_of_cos (A : FunCalc I) (u : 𝕜) (h : I.cos u = 0) : I.sin u ≠ 0 :=
  fun h' => by simpa [h, h'] using A.sq u

theorem FunCalc.cos_ne_of_sin (A : FunCalc I) (u : 𝕜) (h : I.sin u = 0) : I.cos u ≠ 0 :=
  fun h' => by simpa [h, h'] using A.sq u

theorem FunCalc.cosh_ne_of_sinh (A : FunCalc I) (u : 𝕜) (h : I.fn .sinh u = 0) :
    I.fn .cosh u ≠ 0 := fun h' => by simpa [h, h'] using A.hsq u

end OSR.FractionalPower
