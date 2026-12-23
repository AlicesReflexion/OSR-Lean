module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_5_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_5_1

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.5.1 #2: rewriting as another integral. -/
theorem rubi751r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env _ t hF
  simp [rule2, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c ^ 2 * x ^ 2)⁻¹) hbb (fun x => by ring)
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c ^ 2 * x ^ 2)⁻¹) 2 := hbbn.1
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne hbbr4.self_of_nhds (K.ne_of_closed_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_of_closed_neg_one hbbs4.self_of_nhds
  have hg1 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ P.powDefined (c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbbr4, hbbs4] with x hba hbb hbbr4 hbbs4
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (x * I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr4, hbbs4] with x hba hbb hbbr4 hbbs4
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (chain (f := fun v => (c * v)⁻¹)
    (ic.arcsinh_at (r := 1 + (c ^ 2 * t ^ 2)⁻¹) hbb.self_of_nhds (by ring))
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind)))).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbbr4 hbbs4 h1
  generalize I.root (1 + (c ^ 2 * t ^ 2)⁻¹) 2 = z1 at *
  generalize I.fn Op1.arcsinh ((c * t)⁻¹) = z2 at *
  field_simp
  grind

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi751r2_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi751r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.5.1 #8: lowering `m` by 1. -/
theorem rubi751r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions
      rule8.body rule8.result
      rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbcn := ic.arcsinh_near (r := fun x => 1 + (c ^ 2 * x ^ 2)⁻¹) hbc (fun x => by ring)
  have hbcr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c ^ 2 * x ^ 2)⁻¹) 2 := hbcn.1
  have hbcs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbcr52 := ic.root_sq _ hbcr5.self_of_nhds
  have hbcs5u0 := ic.radicand_ne hbcr5.self_of_nhds (K.ne_of_closed_neg_one hbcs5.self_of_nhds)
  have hbcs50 := K.ne_of_closed_neg_one hbcs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ P.powDefined (c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbcr5, hbcs5] with x hba hbb hbc hbcr5 hbcs5
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcs50 := K.ne_of_closed_neg_one hbcs5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbcr5, hbcs5] with x hba hbb hbc hbcr5 hbcs5
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcs50 := K.ne_of_closed_neg_one hbcs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((chain (f := fun v => (c * v)⁻¹)
    (ic.arcsinh_at (r := 1 + (c ^ 2 * t ^ 2)⁻¹) hbc.self_of_nhds (by ring))
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbcr5 hbcs5 hd1 hd2 h1 hp1 hp2
  generalize I.root (1 + (c ^ 2 * t ^ 2)⁻¹) 2 = z1 at *
  generalize I.fn Op1.arcsinh ((c * t)⁻¹) = z2 at *
  generalize P.pow (d * t) (m + (-1)) = W1 at *
  generalize P.pow (d * t) (m + 1) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule8_fractional_real : rule8.HoldsF .real :=
  rubi751r8_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  rubi751r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule5_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule5.x rule5.conditions rule5.body rule5.result
      rule5.integrals rule5.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_inv (by decide) hd; ⟨hv, .mul_left (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.inv_mul K)))) (.inv_one K hv)⟩

theorem rule5_fractional_real : CRule.HoldsF rule5 .real :=
  rule5_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule5_fractional_complex : CRule.HoldsF rule5 .complex :=
  rule5_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

theorem rule6_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule6.x rule6.conditions rule6.body rule6.result
      rule6.integrals rule6.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_inv (by decide) hd; ⟨hv, .mul_left (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.inv_mul K)))) (.inv_one K hv)⟩

theorem rule6_fractional_real : CRule.HoldsF rule6 .real :=
  rule6_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule6_fractional_complex : CRule.HoldsF rule6 .complex :=
  rule6_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule22_fractional_real : CRule.HoldsF rule22 .real :=
  antiderivSubstHoldsF_sign (by decide) fun env H₀ => by
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 8)
      rfl))
    have hp₁ : ∃ k : ℤ, env "p" + 2⁻¹ = k := by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨-1, fun v => v⁻¹, fun v hF => ?_⟩
    dsimp only [rule22] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, hcv, k⟩ := hF₀
    have hv : v ≠ 0 := right_ne_zero_of_mul hcv
    have hp := RealRule.half_not_int hp₁
    have hU := RealRule.pos_of_not_int hp k₁
    have hv' := abs_pos.2 hv
    have eU : env "d" + env "e" * v ^ 2 = v ^ 2 * (env "e" + env "d" * (v ^ 2)⁻¹) := by
      field_simp
      ring
    have hB : 0 < env "e" + env "d" * (v ^ 2)⁻¹ := by
      rw [eU] at hU
      exact (mul_pos_iff_of_pos_left (by positivity)).1 hU
    have hk : ∃ k : ℤ, 2 * (env "p" + 1) = k := by
      obtain ⟨j, hj⟩ := hp₁
      exact ⟨2 * j + 1, by push_cast; rw [← hj]; ring⟩
    have e₁ : (env "d" + env "e" * v ^ 2) ^ env "p" = (v ^ 2) ^ env "p" * (env "e" + env "d" * (v⁻¹)
      ^ 2) ^ env "p" := by
      rw [eU, Real.mul_rpow (by positivity) hB.le, inv_pow]
    have e₂ : (v⁻¹) ^ (2 * (env "p" + 1)) = ((v ^ 2) ^ env "p")⁻¹ * (v⁻¹ * |v|⁻¹) := by
      rw [RealRule.rpow_odd (inv_ne_zero hv) hk hp, inv_pow, Real.inv_rpow (by positivity), abs_inv]
    have e₃ : v⁻¹ * (env "c")⁻¹ = (env "c" * v)⁻¹ := by rw [mul_inv, mul_comm]
    have p₁ := Real.rpow_pos_of_pos (show 0 < v ^ 2 by positivity) (env "p")
    have hB' : 0 < env "e" + env "d" * (v⁻¹) ^ 2 := by rwa [inv_pow]
    rw [e₁, e₂, e₃]
    have hs := Real.sqrt_pos.2 hB
    refine ⟨hv, hv, fun E hE hx => ?_, ⟨⟨.inl hB', hc, k⟩, .inr ⟨inv_ne_zero hv, hk⟩, by
      positivity⟩, _,
      RealRule.hasStrictDerivAt_inv hv, by simp [hv], ?_⟩
    · rw [hx, hE "d" (by decide) (by decide), hE "e" (by decide) (by decide)]
      refine ⟨⟨hU.le, ⟨pow_ne_zero 2 hv, hB.le⟩, by positivity⟩, ?_⟩
      rw [eU, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq_eq_abs]
      generalize √(env "e" + env "d" * (v ^ 2)⁻¹) = S at hs ⊢
      field_simp
    · generalize (v ^ 2) ^ env "p" = Q at *
      generalize (env "e" + env "d" * (v⁻¹) ^ 2) ^ env "p" = B
      generalize (env "a" + env "b" * Real.arsinh (env "c" * v)⁻¹) ^ env "n" = T
      have a₁ := abs_mul_abs_self v
      generalize |v| = a at *
      field_simp
      linear_combination -(B * T) * a₁

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  simp only [show (1 + 1 * (c ^ 2 * x ^ 2)⁻¹ : 𝕜) = 1 + (c * x)⁻¹ ^ 2 from by ring]
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (c * x) ^ 2 + 1 ≠ 0 := inv_sq_add_ne (fun h => H7 (by linear_combination h))
      (ic.arcsinh_root _ H8).2 (by ring)
  have hn2 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : x ≠ 0 := fun h => H7 (by linear_combination c * h)
  have hn5 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + (c * x)⁻¹ ^ 2 = ((c ^ 2 * x ^ 2 + 1)) / (c ^ 2 * x ^ 2) by (field_simp)]
    exact div_ne_zero (hn3) (mul_ne_zero (pow_ne_zero _ H5) (pow_ne_zero _ hn4))
  have hn6 : x ^ 2 * I.root (1 + (c * x)⁻¹ ^ 2) 2 ≠ 0 := by
    rw [show x ^ 2 * I.root (1 + (c * x)⁻¹ ^ 2) 2 = I.root (1 + (c * x)⁻¹ ^ 2) 2 * x ^ 2 by ring]
    exact mul_ne_zero ((L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
        (ic.arcsinh_root _ H8).1) hn5)) (pow_ne_zero _ hn4)
  have hn7 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn8 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn7)
  have hn9 : c * e * (m + 1) ≠ 0 := by
    rw [show c * e * (m + 1) = c * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H2)) (hn7)
  refine ⟨⟨hp1.1, ⟨(by rw [← mul_pow]; exact pow_ne_zero 2 H7),
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H8).1)⟩, hn6⟩, ⟨⟨⟨⟨hp1.1,
      H7, H8⟩, hn8⟩, hn9⟩, fun _ => FnDeriv.arcsinh ic H8 rfl⟩, ?_⟩
  have hx1 : I.root (1 + (c
      * x)⁻¹ ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H8).1) hn5)
  have hn10 : m + 1 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.fn .arcsinh (c * x)⁻¹ = X2 at *
  generalize I.root (1 + (c * x)⁻¹ ^ 2) 2 = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_reduction Laws.real .real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_reduction Laws.complex .complex

end

end OSR.Rubi.S7_5_1
