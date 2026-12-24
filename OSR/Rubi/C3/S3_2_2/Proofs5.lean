module

public import OSR.HeadSemantics
public import OSR.Rubi.C3.S3_2_2.Stated3
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombinationPowerFactor
public import OSR.Toolkit.LogarithmFactor
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: a locally constant factor in a logarithm

RUBI substitutes one term for another in the result; they differ by a factor that does not change
with `x` near a point off the branch cuts (`OSR.Toolkit.quotient_factor_eventually_const`).  The integral that remains has
this factor written out. -/

namespace OSR.Rubi.S3_2_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- Where the integrand has a value, so do its two powers. -/
theorem rule16_powers (I : Interp 𝕜) (P : PowerExt I) (ρ : String → 𝕜) (h : DefinedF I P ρ rule16.body) :
    P.powDefined (ρ "u0" + ρ "u1" * ρ "x") (ρ "n") ∧ P.powDefined (ρ "v0" + ρ "v1" * ρ "x") (ρ "mn") := by
  simp only [rule16, DefinedF, evalF, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and] at h
  tauto

/-- The new integrand has the value of the old one, wherever `(u/v)^n` has a value too. -/
theorem rule16_same (L : Laws I P) (ρ : String → 𝕜) (h : DefinedF I P ρ rule16.body)
    (hn : ρ "n" + ρ "mn" = 0)
    (d2 : P.powDefined ((ρ "u0" + ρ "u1" * ρ "x") * (ρ "v0" + ρ "v1" * ρ "x")⁻¹) (ρ "n")) :
    DefinedF I P ρ rule16.integrals.head!.2 ∧
      evalF I P ρ rule16.integrals.head!.2 = evalF I P ρ rule16.body := by
  simp only [rule16, List.head!, DefinedF, evalF, evalArgsF, DefinedArgsF, L.pow.pow_neg_one, Int.cast_neg,
    Int.cast_one, Int.reduceNeg, true_and, and_true, ne_eq, Expr.closed, Bool.false_eq_true, false_and,
    false_or] at h ⊢
  have hm : P.powDefined (ρ "v0" + ρ "v1" * ρ "x") (ρ "mn") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_opposite hm
  obtain ⟨-, e2⟩ := L.pow_opposite d2
  have hv := L.pow.ne_zero _ _ hm
  rw [show -1 * ρ "mn" = ρ "n" by linear_combination -hn] at d1 e1
  generalize (ρ "v0" + ρ "v1" * ρ "x") = v at *
  generalize (ρ "u0" + ρ "u1" * ρ "x") = u at *
  have n1 : P.pow v (ρ "n") ≠ 0 := fun h0 => by simp [h0] at e1
  have n2 : P.pow (u * v⁻¹) (ρ "n") ≠ 0 := fun h0 => by simp [h0] at e2
  have e3 : P.pow v (ρ "mn") = (P.pow v (ρ "n"))⁻¹ :=
    eq_inv_of_mul_eq_one_left e1
  have k : ρ "e" * (P.pow u (ρ "n") * (P.pow v (ρ "n") * P.pow (u * v⁻¹) (ρ "n"))⁻¹) *
      P.pow (u * v⁻¹) (ρ "n") = ρ "e" * P.pow u (ρ "n") * P.pow v (ρ "mn") := by
    rw [e3]
    generalize P.pow (u * v⁻¹) (ρ "n") = q at n2
    field_simp
  have n3 : P.powDefined (P.pow v (ρ "n") * P.pow (u * v⁻¹) (ρ "n")) (-1) := by
    simpa using L.pow.int_defined _ (-1) (mul_ne_zero n1 n2)
  have n4 : P.powDefined v (-1) := by simpa using L.pow.int_defined _ (-1) hv
  rw [k]
  tauto

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real := by
  refine ⟨by simp [Supported, rule16.heads], fun E _ => antiderivRecHoldsF_same (by decide)
    fun env hc v hF => ?_⟩
  have h1 := hc _ List.mem_cons_self
  simp [CondF, evalF, DefinedF] at h1
  change DefinedF _ _ (Function.update env "x" v) _ at hF
  refine rule16_same (.realWith E) (Function.update env "x" v) hF (by simpa using h1) ?_
  obtain ⟨h2, h3⟩ := rule16_powers _ _ _ hF
  simp only [String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    PowerExt.realWith] at h2 h3 ⊢
  generalize env "u0" + env "u1" * v = a at *
  generalize env "v0" + env "v1" * v = b at *
  have ha : a ≠ 0 := h2.elim (fun h => ne_of_gt h) (·.1)
  have hb : b ≠ 0 := h3.elim (fun h => ne_of_gt h) (·.1)
  rcases h2 with h2 | ⟨-, k, hk⟩
  · rcases h3 with h3 | ⟨-, k, hk⟩
    · exact .inl (by positivity)
    · exact .inr ⟨mul_ne_zero ha (inv_ne_zero hb), -k, by push_cast; linear_combination h1 - hk⟩
  · exact .inr ⟨mul_ne_zero ha (inv_ne_zero hb), k, hk⟩

/-- Over ℂ the points where `u/v` is a negative real number are left out. -/
theorem rule16_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule16.conditions rule16.body rule16.offCutComplex := by
  intro env hc t ht
  have h1 : ∀ᶠ v in 𝓝 t, env "v0" + env "v1" * v ≠ 0 := ht.mono fun v hv => by
    simpa using (Laws.complexWith E).pow.ne_zero _ _ (rule16_powers _ _ _ hv).2
  have hd : ∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env "x" v) (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))
        (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) :=
    h1.mono fun v hv => by simp [DefinedF, evalF, hv]
  have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 : env "u1" * env "v0" + -(env "u0" * env "v1") ≠ 0 ∨
      env "u1" * (env "v1")⁻¹ ∈ Complex.slitPlane ∧ env "v1" ≠ 0 := by
    simp [CondF, evalF, DefinedF, (Laws.complexWith E).pow.pow_neg_one] at h2
    refine h2.imp id fun ⟨h5, h6⟩ => ?_
    have h7 : ∀ k : ℤ, (2⁻¹ : ℂ) ≠ k := fun k hk => by
      have : ((2 * k : ℤ) : ℂ) = (1 : ℤ) := by
        push_cast
        rw [← hk]
        norm_num
      have := Int.cast_injective this
      omega
    refine ⟨h6.elim (fun ⟨k, hk, _⟩ => (h7 k ((intValue?_eq _ _).1 hk)).elim) fun h =>
      h.elim id fun ⟨_, k, hk⟩ => (h7 k hk).elim, h5.elim id ((Laws.complexWith E).pow.ne_zero _ _)⟩
  by_cases h4 : env "u1" * env "v0" + -(env "u0" * env "v1") = 0
  · obtain ⟨h5, h6⟩ := h3.resolve_left (not_not.2 h4)
    refine Filter.Eventually.frequently (eventually_eventually_nhds.2 ?_)
    filter_upwards [ht, hd, h1] with v h7 h8 h9
    refine (definedF_cutAway_complex _ _).2 ⟨h7, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    refine ⟨h8, ?_⟩
    simp only [evalF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, Int.cast_neg, Int.cast_one, (Laws.complexWith E).pow.pow_neg_one]
    convert h5 using 1
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h9 h6]
    linear_combination -h4
  · have h5 : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
        [.ne (.app2 .add (.app2 .mul (.var "u1") (.var "v0")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "u0"))
          (.var "v1"))) (.int 0)] rule16.body rule16.offCutComplex := by
      refine cutThin_of_varies fun env hc t ht e he => ?_
      obtain rfl := List.mem_singleton.1 he
      have h1 : ∀ᶠ v in 𝓝 t, env "v0" + env "v1" * v ≠ 0 := ht.mono fun v hv => by
        simpa using (Laws.complexWith E).pow.ne_zero _ _ (rule16_powers _ _ _ hv).2
      have h2 := hc _ List.mem_cons_self
      simp [CondF, evalF, DefinedF] at h2
      refine ⟨h1.mono fun v hv => by simp [DefinedF, evalF, hv], (Varies.moebius (a := env "u0")
        (by simpa using h2) h1).congr fun v => ?_⟩
      simp [evalF, (Laws.complexWith E).pow.pow_neg_one]
    exact h5 env (by simpa [CondF, evalF, DefinedF] using h4) t ht

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex := by
  refine ⟨by simp [Supported, rule16.heads], fun E _ => ⟨rule16_thin E, antiderivRecHoldsF_same (by decide)
    fun env hc v hF => ?_⟩⟩
  have h1 := hc _ List.mem_cons_self
  simp [CondF, evalF, DefinedF] at h1
  obtain ⟨hF, hs⟩ := (definedF_cutAway_complex _ _).1 hF
  have h2 := (hs _ List.mem_cons_self).2
  simp only [evalF, Int.cast_neg, Int.cast_one, (Laws.complexWith E).pow.pow_neg_one] at h2
  exact ⟨(rule16_same (.complexWith E) (Function.update env "x" v) hF (by simpa using h1) (.inl h2)).1,
    (rule16_same (.complexWith E) (Function.update env "x" v) hF (by simpa using h1) (.inl h2)).2.trans (evalF_cutAway _ _).symm⟩

end

end OSR.Rubi.S3_2_2
