module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.BranchCuts

@[expose] public section

/-! # A logarithm and two integrals at a cube root

Results `A + c₁ ∫ H₁ + c₂ ∫ H₂`, where both integrals are taken at the same `y = g(x)` and `A` is
free of integrals (`antiderivSubstHoldsF_two`), and the partial fractions of `1/((a + b x) u)` and
`1/((a + b x) u²)` for `u³ = c + d x`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x n₁ n₂ : String}
  {cs : List Cond} {F G H₁ H₂ g : Expr}

theorem antiderivSubstHoldsF_two (hn : n₂ ≠ n₁)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ (c₁ c₂ : 𝕜) (A : 𝕜 → 𝕜), ∀ t : 𝕜,
      DefinedF I P (Function.update env x t) F → ∃ g' A' : 𝕜,
        DefinedF I P (Function.update env x t) g ∧
        HasDerivAt (fun v => evalF I P (Function.update env x v) g) g' t ∧
        (∀ᶠ u in 𝓝 (evalF I P (Function.update env x t) g),
          DefinedF I P (Function.update env x u) H₁ ∧ DefinedF I P (Function.update env x u) H₂) ∧
        HasDerivAt A A' t ∧
        evalF I P (Function.update env x t) F =
          A' + c₁ * (evalF I P (Function.update env x (evalF I P (Function.update env x t) g)) H₁ * g') +
            c₂ * (evalF I P (Function.update env x (evalF I P (Function.update env x t) g)) H₂ * g') ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          DefinedF I P (substEnvF I P env [n₁, n₂] [(n₁, g), (n₂, g)] Φ x t) G ∧
          evalF I P (substEnvF I P env [n₁, n₂] [(n₁, g), (n₂, g)] Φ x t) G =
            A t + c₁ * Φ n₁ (evalF I P (Function.update env x t) g) +
              c₂ * Φ n₂ (evalF I P (Function.update env x t) g)) :
    AntiderivSubstHoldsF I P x cs F G [(n₁, H₁), (n₂, H₂)] [(n₁, g), (n₂, g)] := by
  intro env hcs t hF
  obtain ⟨c₁, c₂, A, h⟩ := h env hcs
  have a₁ : ∀ v, substAtF I P env [(n₁, g), (n₂, g)] x n₁ v = evalF I P (Function.update env x v) g :=
    fun v => by simp [substAtF]
  have a₂ : ∀ v, substAtF I P env [(n₁, g), (n₂, g)] x n₂ v = evalF I P (Function.update env x v) g :=
    fun v => by simp [substAtF, List.lookup, beq_false_of_ne hn]
  obtain ⟨g', A', hg, hd, hH, hA, hFt, -⟩ := h t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hF.mono fun v hv => ?_, ?_⟩⟩
  · rcases List.mem_cons.1 hi with rfl | hi
    · refine ⟨hF.mono fun v hv g₁ h₁ => ?_, by rw [a₁]; exact hH.mono fun _ h => h.1⟩
      obtain rfl : g = g₁ := by simpa using h₁
      obtain ⟨-, -, hg, -⟩ := h v hv
      exact hg
    · obtain rfl := List.mem_singleton.1 hi
      refine ⟨hF.mono fun v hv g₁ h₁ => ?_, by rw [a₂]; exact hH.mono fun _ h => h.2⟩
      obtain rfl : g = g₁ := by simpa [List.lookup, beq_false_of_ne hn] using h₁
      obtain ⟨-, -, hg, -⟩ := h v hv
      exact hg
  · obtain ⟨-, -, -, -, -, -, -, hG⟩ := h v hv
    exact (hG Φ).1
  · have h₁ := hΦ (n₁, H₁) (by simp)
    have h₂ := hΦ (n₂, H₂) (by simp)
    simp only [a₁, a₂] at h₁ h₂
    have := (hA.add ((h₁.comp t hd).const_mul c₁)).add ((h₂.comp t hd).const_mul c₂)
    rw [← hFt] at this
    refine this.congr_of_eventuallyEq (hF.mono fun v hv => ?_)
    obtain ⟨-, -, -, -, -, -, -, hG⟩ := h v hv
    exact (hG Φ).2

/-- `antiderivSubstHoldsF_two` in terms of `Dom` and `val`. -/
theorem Laws.subst_two (L : Laws I P) (hn : n₂ ≠ n₁)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∃ (c₁ c₂ : 𝕜) (A y : 𝕜 → 𝕜),
      (∀ v, val I P (Function.update env x v) g = y v) ∧ ∀ t : 𝕜,
      Dom I P (Function.update env x t) F → ∃ g' A' : 𝕜,
        Dom I P (Function.update env x t) g ∧ HasDerivAt y g' t ∧
        (∀ᶠ u in 𝓝 (y t), Dom I P (Function.update env x u) H₁ ∧
          Dom I P (Function.update env x u) H₂) ∧
        HasDerivAt A A' t ∧
        val I P (Function.update env x t) F =
          A' + c₁ * (val I P (Function.update env x (y t)) H₁ * g') +
            c₂ * (val I P (Function.update env x (y t)) H₂ * g') ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          Dom I P (substEnvF I P env [n₁, n₂] [(n₁, g), (n₂, g)] Φ x t) G ∧
          val I P (substEnvF I P env [n₁, n₂] [(n₁, g), (n₂, g)] Φ x t) G =
            A t + c₁ * Φ n₁ (y t) + c₂ * Φ n₂ (y t)) :
    AntiderivSubstHoldsF I P x cs F G [(n₁, H₁), (n₂, H₂)] [(n₁, g), (n₂, g)] := by
  refine antiderivSubstHoldsF_two hn fun env hc => ?_
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  obtain ⟨c₁, c₂, A, y, hy, h⟩ := h env (hc' cs hc)
  have hy' : ∀ v, evalF I P (Function.update env x v) g = y v := fun v => (L.read _ _).1.trans (hy v)
  refine ⟨c₁, c₂, A, fun t hF => ?_⟩
  obtain ⟨g', A', h1, h2, h3, h4, h5, h6⟩ := h t ((L.read _ _).2.1 hF)
  simp only [hy']
  refine ⟨g', A', (L.read _ _).2.2 h1, h2, h3.mono fun u hu =>
    ⟨(L.read _ _).2.2 hu.1, (L.read _ _).2.2 hu.2⟩, h4, ?_, fun Φ =>
      ⟨(L.read _ _).2.2 (h6 Φ).1, (L.read _ _).1.trans (h6 Φ).2⟩⟩
  rw [(L.read _ F).1, (L.read _ H₁).1, (L.read _ H₂).1]
  exact h5
end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `1/3` and `2/3` are no integers. -/
theorem of_thirds {e : 𝕜} {Q : ℤ → Prop} {p : Prop} (he : e = 1 * 3⁻¹ ∨ e = 2 * 3⁻¹)
    (h : (∃ n : ℤ, e = n ∧ Q n) ∨ p) : p := by
  refine h.resolve_left ?_
  rintro ⟨n, hn, -⟩
  rcases he with rfl | rfl
  · have h1 : (1 : 𝕜) = n * 3 := by rw [← hn]; field_simp
    have h1 : (1 : ℤ) = n * 3 := by exact_mod_cast h1
    omega
  · have h1 : (2 : 𝕜) = n * 3 := by rw [← hn]; field_simp
    have h1 : (2 : ℤ) = n * 3 := by exact_mod_cast h1
    omega

/-- `u = z^(1/3)` for `z = c + d x`. -/
theorem PolyLaws.cube_root (L : PolyLaws I P) {c d x : 𝕜}
    (h : P.powDefined (c + d * x) (1 * 3⁻¹)) :
    P.pow (c + d * x) (1 * 3⁻¹) ^ 3 = c + d * x ∧ P.pow (c + d * x) (1 * 3⁻¹) ≠ 0 ∧
      HasDerivAt (fun v => P.pow (c + d * v) (1 * 3⁻¹))
        (d * (3 * P.pow (c + d * x) (1 * 3⁻¹) ^ 2)⁻¹) x := by
  have z0 := L.pow.ne_zero _ _ h
  have u0 := L.alg.ne_zero _ _ h
  have e : P.pow (c + d * x) (1 * 3⁻¹) ^ 3 = c + d * x := by
    have := (L.alg.mul_int _ _ 3 h).2
    rw [show (1 * 3⁻¹ : 𝕜) * ((3 : ℤ) : 𝕜) = 1 by push_cast; field_simp, L.pow.pow_one] at this
    exact_mod_cast this.symm
  refine ⟨e, u0, ?_⟩
  have h1 : HasDerivAt (fun v => c + d * v) d x := by
    simpa using ((hasDerivAt_id x).const_mul d).const_add c
  refine ((L.pow.deriv _ _ h).comp x h1).congr_deriv ?_
  have h2 := L.pow.pow_add_int (c + d * x) (1 * 3⁻¹) (-1) z0
  rw [show (1 * 3⁻¹ : 𝕜) - 1 = 1 * 3⁻¹ + ((-1 : ℤ) : 𝕜) by push_cast; ring, h2, zpow_neg_one]
  nth_rw 2 [← e]
  generalize P.pow (c + d * x) (1 * 3⁻¹) = u at *
  field_simp

/-- `u = z^(1/3)` and `z^(2/3) = u²`, from the second one. -/
theorem PolyLaws.cube_root_sq (L : PolyLaws I P) {z : 𝕜} (h : P.powDefined z (2 * 3⁻¹)) :
    P.powDefined z (1 * 3⁻¹) ∧ P.pow z (2 * 3⁻¹) = P.pow z (1 * 3⁻¹) ^ 2 := by
  have h1 : P.powDefined z (1 * 3⁻¹) := L.pow_of_nonint _ _ _ (by
    rintro ⟨k, hk⟩
    have : (2 : 𝕜) = k * 3 := by rw [← hk]; field_simp
    have : (2 : ℤ) = k * 3 := by exact_mod_cast this
    omega) h
  refine ⟨h1, ?_⟩
  have := (L.alg.mul_int _ _ 2 h1).2
  rw [show (1 * 3⁻¹ : 𝕜) * ((2 : ℤ) : 𝕜) = 2 * 3⁻¹ by push_cast; ring] at this
  exact_mod_cast this

omit [CharZero 𝕜] in
/-- The denominators of the partial fractions, for `u³ - r³ = d w/b ≠ 0`. -/
theorem cube_factors {b d r u w : 𝕜} (hd : d ≠ 0) (hw : w ≠ 0) (h : b * (u ^ 3 - r ^ 3) = d * w) :
    r + -1 * u ≠ 0 ∧ r ^ 2 + r * u + u ^ 2 ≠ 0 := by
  have h1 : -b * (r + -1 * u) * (r ^ 2 + r * u + u ^ 2) = d * w := by linear_combination h
  have h2 := h1 ▸ mul_ne_zero hd hw
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h2), right_ne_zero_of_mul h2⟩

theorem cube_fractions_one {b d r u w k : 𝕜} (hb : b ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0)
    (hw : w ≠ 0) (hu : u ≠ 0) (h : b * (u ^ 3 - r ^ 3) = d * w) :
    1 * (w * u)⁻¹ = -1 * ((k * w)⁻¹ * (k * b)) * (2 * b * r)⁻¹ +
      -1 * 3 * (2 * b * r)⁻¹ * (1 * (r + -1 * u)⁻¹ * (d * (3 * u ^ 2)⁻¹)) +
      3 * (2 * b)⁻¹ * (1 * (r ^ 2 + r * u + u ^ 2)⁻¹ * (d * (3 * u ^ 2)⁻¹)) := by
  obtain ⟨h1, h2⟩ := cube_factors hd hw h
  have h3 : w = b * (u ^ 3 - r ^ 3) * d⁻¹ := by rw [h]; field_simp
  have h4 : u ^ 3 - r ^ 3 = -(r + -1 * u) * (r ^ 2 + r * u + u ^ 2) := by ring
  rw [h4] at h3
  generalize hD : r + -1 * u = D at *
  generalize hE : r ^ 2 + r * u + u ^ 2 = E at *
  subst h3
  field_simp
  subst hD hE
  ring

theorem cube_fractions_two {b d r u w k : 𝕜} (hb : b ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0)
    (hw : w ≠ 0) (hu : u ≠ 0) (h : b * (u ^ 3 - r ^ 3) = d * w) :
    1 * (w * u ^ 2)⁻¹ = -1 * ((k * w)⁻¹ * (k * b)) * (2 * b * r ^ 2)⁻¹ +
      -1 * 3 * (2 * b * r ^ 2)⁻¹ * (1 * (r + -1 * u)⁻¹ * (d * (3 * u ^ 2)⁻¹)) +
      -1 * 3 * (2 * b * r)⁻¹ * (1 * (r ^ 2 + r * u + u ^ 2)⁻¹ * (d * (3 * u ^ 2)⁻¹)) := by
  obtain ⟨h1, h2⟩ := cube_factors hd hw h
  have h3 : w = b * (u ^ 3 - r ^ 3) * d⁻¹ := by rw [h]; field_simp
  have h4 : u ^ 3 - r ^ 3 = -(r + -1 * u) * (r ^ 2 + r * u + u ^ 2) := by ring
  rw [h4] at h3
  generalize hD : r + -1 * u = D at *
  generalize hE : r ^ 2 + r * u + u ^ 2 = E at *
  subst h3
  field_simp
  subst hD hE
  ring
end

end OSR.Toolkit
