module

public import OSR.Rubi.C8.S8_10.Stated2
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.HypergeometricIntegrals
public import OSR.Toolkit.BesselJ
public import OSR.Toolkit.IncompleteGammaSeries
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.10: proofs (core v2 layout, docs/core-v2.md)

The rule for a non-integer order, in any interpretation with the power laws (`PowerCalc`) and
`HypergeometricPFQ` (`PFQCalc`). -/

namespace OSR.Rubi.S8_10

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- `J` for an order that is not an integer: on `D` it is
`(u/2)ⁿ/Γ(n + 1) ₀F₁(; n + 1; -u²/4)`; `g` is the gamma function. -/
structure BesselSeries {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I)
    (F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜) (J : 𝕜 → 𝕜 → 𝕜) (g : 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  eq : ∀ n : 𝕜, (∀ k : ℤ, n ≠ k) → ∀ u ∈ D, J n u =
    P.pow u n * (P.pow 2 n)⁻¹ * (g (n + 1))⁻¹ * F 0 {n + 1} (-(4⁻¹ * u ^ 2))
  pow : ∀ a, ∀ u ∈ D, P.powDefined u a
  two : ∀ a, P.powDefined 2 a ∧ P.pow 2 a ≠ 0
  gamma : ∀ n : 𝕜, (∀ k : ℤ, n ≠ k) → g (n + 1) ≠ 0 ∧ g (n + 2) = (n + 1) * g (n + 1)

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {J : 𝕜 → 𝕜 → 𝕜} {g : 𝕜 → 𝕜} {D : Set 𝕜}

theorem listRule3_nondegenerate_holdsF (K : PowerCalc I P) (hc : PFQCalc I F)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (hJ : ∀ n z, I.ext.head ⟨"rubi1", "BesselJ"⟩ [n, z] = J n z)
    (hJ' : ∀ n z : 𝕜, (∀ k : ℤ, n ≠ k) → (I.ext.headDefined ⟨"rubi1", "BesselJ"⟩ [n, z] ↔ z ∈ D))
    (bs : BesselSeries I P F J g D) :
    AntiderivHoldsUnderF I P "x" listRule3_nondegenerate.conditions listRule3_nondegenerate.body
      listRule3_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule3_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hJ, hg, hg', hc.head1, hc.dom1,
    K.pow_neg_one, K.pow_two, two_ne] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hb, hn⟩ := hcs
  have hn := ne_intCast_of_nint hn
  simp only [hJ' n _ hn] at hF
  have hn1 : ∀ m : ℕ, n + 1 ≠ -m := fun m h => hn (-m - 1) (by push_cast; linear_combination h)
  have hn2 : ∀ m : ℕ, n + 2 ≠ -m := fun m h => hn (-m - 2) (by push_cast; linear_combination h)
  have hs : ∀ m : ℕ, (n + 1) * 2⁻¹ ≠ -m := fun m h => hn (-(2 * m) - 1) (by
    push_cast; linear_combination 2 * h)
  have es : (n + 1) * 2⁻¹ + 1 = (n + 3) * 2⁻¹ := by ring
  have hs' := ne_neg_natCast_add_one hs
  rw [es] at hs'
  obtain ⟨hg1, hg2⟩ := bs.gamma n hn
  have hn0 : n + 1 ≠ 0 := by simpa using hn1 0
  have hg3 : g (n + 2) ≠ 0 := by rw [hg2]; exact mul_ne_zero hn0 hg1
  refine ⟨⟨⟨hF.mono fun v hv => bs.pow _ _ hv, hs', hn1⟩, ⟨(bs.two n).1, hn2⟩,
    .inl ⟨⟨(bs.two n).2, hb⟩, hg3⟩⟩, ?_⟩
  have hu := hF.self_of_nhds
  have hu0 := K.ne_zero _ _ (bs.pow n _ hu)
  obtain ⟨d, h1, h2⟩ := hc.step (a := 0) (b := {n + 1}) (by simp) hs
    (-(4⁻¹ * (a + b * t) ^ 2))
  rw [es] at h1 h2
  have hl : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have H := ((K.hasDerivAt_comp (f := fun v => a + b * v) (bs.pow (n + 1) _ hu) hl).fun_mul
    (h1.comp t ((hl.fun_pow 2).const_mul 4⁻¹).fun_neg)).mul_const
      ((g (n + 2))⁻¹ * (b⁻¹ * (P.pow 2 n)⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have p1 : P.pow (a + b * t) (n + 1) = P.pow (a + b * t) n * (a + b * t) := by
      simpa using K.pow_add_int (a + b * t) n 1 hu0
    rw [bs.eq n hn _ hu, add_sub_cancel_right, p1, hg2]
    have h3 := (bs.two n).2
    simp only [Function.comp]
    generalize F ((n + 1) * 2⁻¹ ::ₘ 0) ((n + 3) * 2⁻¹ ::ₘ {n + 1}) (-(4⁻¹ * (a + b * t) ^ 2)) = A
      at h2 ⊢
    generalize F 0 {n + 1} (-(4⁻¹ * (a + b * t) ^ 2)) = B at h2 ⊢
    generalize P.pow 2 n = p at *
    generalize P.pow (a + b * t) n = q at *
    generalize a + b * t = u at *
    have e : (n + 1) * q * b * A + q * u * (d * -(4⁻¹ * (((2 : ℕ) : 𝕜) * u ^ (2 - 1) * b))) =
        q * b * (n + 1) * B := by
      push_cast
      linear_combination 2 * q * b * h2
    rw [e]
    field_simp
  · simp only [Function.comp, Multiset.insert_eq_cons, Multiset.cons_zero]

theorem pfq_supported_real : Supported HeadSem.real listRule3.heads := by
  simp [Supported, listRule3.heads, Heads.gamma, Heads.besselJ, Heads.hypergeometricPFQ]

theorem pfq_supported_complex : Supported HeadSem.complex listRule3.heads := by
  simp [Supported, listRule3.heads, Heads.gamma, Heads.besselJ, Heads.hypergeometricPFQ]

theorem gamma_shift {n : ℂ} (hn : ∀ k : ℤ, n ≠ k) :
    Complex.Gamma (n + 1) ≠ 0 ∧ Complex.Gamma (n + 2) = (n + 1) * Complex.Gamma (n + 1) := by
  have h : ∀ m : ℕ, n + 1 ≠ -m := fun m h => hn (-m - 1) (by push_cast; linear_combination h)
  refine ⟨Complex.Gamma_ne_zero h, ?_⟩
  rw [← Complex.Gamma_add_one _ (by simpa using h 0)]
  congr 1
  ring

theorem besselJ_eq {n u : ℂ} (hn : ∀ k : ℤ, n ≠ k) (hu : u ∈ Complex.slitPlane) :
    Complex.besselJ n u = u ^ n * ((2 : ℂ) ^ n)⁻¹ * (Complex.Gamma (n + 1))⁻¹ *
      hypergeometricPFQ 0 {n + 1} (-(4⁻¹ * u ^ 2)) := by
  have h0 := Complex.slitPlane_ne_zero hu
  have h1 : (u / 2) ^ n = u ^ n * ((2 : ℂ) ^ n)⁻¹ := by
    have h2 := Complex.log_ofReal_mul (r := 2⁻¹) (by norm_num) h0
    rw [Complex.cpow_def_of_ne_zero (div_ne_zero h0 two_ne_zero), Complex.cpow_def_of_ne_zero h0,
      Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.exp_neg, ← Complex.exp_add]
    have h3 : u / 2 = ((2⁻¹ : ℝ) : ℂ) * u := by push_cast; ring
    have h4 : Complex.log 2 = (Real.log 2 : ℝ) := by
      rw [Complex.ofReal_log zero_le_two]; norm_num
    rw [h3, h2, h4, Real.log_inv]
    push_cast
    ring_nf
  rw [Complex.besselJ, h1, show -(u / 2) ^ 2 = -(4⁻¹ * u ^ 2) by ring]
  simp only [hypergeometricPFQ, Multiset.map_singleton, Multiset.prod_singleton]
  field_simp [(gamma_shift hn).1]

theorem BesselSeries.complex (E : Ext ℂ) : BesselSeries (Interp.complex.withExt E) (.complexWith E)
    hypergeometricPFQ Complex.besselJ Complex.Gamma Complex.slitPlane where
  eq _ hn _ hu := besselJ_eq hn hu
  pow _ _ h := .inl h
  two a := ⟨.inl (.inl (by simp)), by
    change (2 : ℂ) ^ a ≠ 0
    simp [Complex.cpow_eq_zero_iff]⟩
  gamma _ hn := gamma_shift hn

theorem BesselSeries.real (E : Ext ℝ) : BesselSeries (Interp.real.withExt E) (.realWith E)
    realHypergeometricPFQ realBesselJ Real.Gamma (Set.Ioi 0) where
  eq n hn u hu := by
    have hu' : 0 < u := hu
    have h := besselJ_eq (n := n) (u := u) (fun k => by exact_mod_cast hn k)
      (.inl (by simpa using hu'))
    have h1 := hypergeometricPFQ_ofReal (a := 0) (b := {n + 1}) (by simp) (-(4⁻¹ * u ^ 2))
    have h2 : (2 : ℂ) ^ (n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow zero_le_two]; norm_num
    simp only [Multiset.map_zero, Multiset.map_singleton] at h1
    push_cast at h1
    rw [besselJ_ofReal (.inl hu'), h1, h2, ← Complex.ofReal_cpow hu'.le, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.Gamma_ofReal] at h
    exact_mod_cast h
  pow _ _ h := .inl h
  two a := ⟨.inl two_pos, (Real.rpow_pos_of_pos two_pos a).ne'⟩
  gamma n hn := by
    have h := gamma_shift (n := n) fun k => by exact_mod_cast hn k
    have e : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
    have e2 : ((n : ℂ) + 2) = ((n + 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, e2, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
    exact_mod_cast h

theorem listRule3_nondegenerate_v2fractional_real :
    CRule.HoldsFX listRule3_nondegenerate.heads listRule3_nondegenerate .real := by
  refine ⟨pfq_supported_real, fun E hE => ?_⟩
  have hg := hE Heads.gamma (.head _) _ rfl
  have hJ := hE Heads.besselJ (.tail _ (.head _)) _ rfl
  simp only [Ext.Gives, Heads.gamma, Heads.besselJ] at hg hJ
  exact listRule3_nondegenerate_holdsF (PowerCalc.realWith E)
    (.real (.tail _ (.tail _ (.head _))) hE) (fun a => (hg [a]).1) (fun a => (hg [a]).2)
    (fun n z => (hJ [n, z]).1)
    (fun n z hn => (hJ [n, z]).2.trans (or_iff_left fun ⟨k, hk⟩ => hn k hk)) (.real E)

theorem listRule3_nondegenerate_v2fractional_complex :
    CRule.HoldsFX listRule3_nondegenerate.heads listRule3_nondegenerate .complex := by
  refine ⟨pfq_supported_complex, fun E hE => ?_⟩
  have hg := hE Heads.gamma (.head _) _ rfl
  have hJ := hE Heads.besselJ (.tail _ (.head _)) _ rfl
  simp only [Ext.Gives, Heads.gamma, Heads.besselJ] at hg hJ
  exact listRule3_nondegenerate_holdsF (PowerCalc.complexWith E)
    (.complex (.tail _ (.tail _ (.head _))) hE) (fun a => (hg [a]).1) (fun a => (hg [a]).2)
    (fun n z => (hJ [n, z]).1)
    (fun n z hn => (hJ [n, z]).2.trans (or_iff_left fun ⟨k, hk⟩ => hn k hk)) (.complex E)

end

end OSR.Rubi.S8_10
