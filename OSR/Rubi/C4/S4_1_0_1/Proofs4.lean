module

public import OSR.Rubi.C4.S4_1_0_1.Stated3
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a cos u)^m (b sin u)^n du` and the same with `sin` and `cos` exchanged, over ℝ: `z = cos² u` and
`1 - z = sin² u`, which is not `0` where `(b sin u)^n` is defined.  With `q = (n-1)/2 - k` for RUBI's
`k = IntPart[(n-1)/2]`, `(b sin u)^(2q) / (sin² u)^q` is constant on each interval.

Over ℂ `sin² u` can be on the cut of the power in the result where the integrand is defined. -/

namespace OSR.Rubi.S4_1_0_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule18_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I) (sqd : ∀ u q : 𝕜, u ≠ 0 → P.powDefined (u ^ 2) q)
    (off : ∀ u, I.sin u ≠ 0 → Off (I.cos u ^ 2))
    (pos : ∀ m : 𝕜, I.lt (-1) m → ¬NonposInt ((1 + m) * 2⁻¹)) :
    AntiderivHoldsUnderF I P "x" rule18_nondegenerate.conditions rule18_nondegenerate.body rule18_nondegenerate.result := by
  intro env hcs t hF
  simp [rule18_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨ha, hf, -, hb, -, ⟨hk, j, hj⟩, hm⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ¬NonposInt ((1 + m) * 2⁻¹) := hm.elim
    (fun h => Hyp2F1Calc.not_nonposInt_of h) (pos m)
  generalize I.ext.fn "k" [(n + -1) * 2⁻¹] = k at *
  subst hj
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [add_comm, h]; simp⟩
  set q := (n + -1) * 2⁻¹ + -(j : 𝕜) with hq
  have en : 2 * q = n + ((-(2 * j + 1) : ℤ) : 𝕜) := by rw [hq]; push_cast; field_simp; ring
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have ne2 : ∀ v, P.powDefined (b * I.sin (e + f * v)) n → I.sin (e + f * v) ≠ 0 := fun v hv =>
    right_ne_zero_of_mul (K.ne_zero _ _ hv)
  have c0 := ne2 t p2
  have s0 : I.cos (e + f * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ p1)
  refine ⟨⟨⟨⟨⟨⟨hk, by simpa using K.int_defined b (2 * j + 1) hb⟩, hk,
    hF2.mono fun v hv => K.defined_of_eq _ hv en⟩, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨hk, hF2.mono fun v hv => sqd _ _ (ne2 v hv)⟩,
    hF2.mono fun v hv => .inl ⟨⟨⟨ha, hf⟩, hm1⟩, A.ne_zero _ _ (sqd _ _ (ne2 v hv))⟩⟩,
    hF2.mono fun v hv => .inr ⟨by ring, hB, .inl (off _ (ne2 v hv))⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt (fun v => I.cos (e + f * v)) (-I.sin (e + f * t) * f) t := (C.cos _).comp t hl
  have dc : HasDerivAt (fun v => I.sin (e + f * v)) (I.cos (e + f * t) * f) t := (C.sin _).comp t hl
  have d1 := K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) (p := 2 * q)
    (K.defined_of_eq _ p2 en) (dc.const_mul b)
  have d2 := K.hasDerivAt_comp' (f := fun v => a * I.cos (e + f * v)) (p := m + 1)
    (K.defined_add_one p1) (ds.const_mul a)
  have d3 := K.hasDerivAt_comp' (f := fun v => I.sin (e + f * v) ^ 2) (p := q) (sqd _ _ c0)
    (dc.fun_pow 2)
  have n3 := A.ne_zero _ _ (sqd _ q c0)
  have h := (H.mul_left_symm (a := (1 + -n) * 2⁻¹) (b := (1 + m) * 2⁻¹) (c := (3 + m) * 2⁻¹)
    (p := (n + -1) * 2⁻¹) (ρ := -(2 * f * I.sin (e + f * t) * (I.cos (e + f * t))⁻¹))
    (y := fun v => P.pow (b * I.sin (e + f * v)) (2 * q) * P.pow (a * I.cos (e + f * v)) (m + 1) *
      (P.pow (I.sin (e + f * v) ^ 2) q)⁻¹) (z := fun v => I.cos (e + f * v) ^ 2) hB (by ring)
    (by ring) (off _ c0) (((d1.fun_mul d2).fun_mul (d3.fun_inv n3)).congr_deriv (by
      push_cast
      field_simp
      ring)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).const_mul
        (-(P.pow b (2 * j + 1) * ((m + 1)⁻¹ * (f⁻¹ * a⁻¹))))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have e1 : 1 - I.cos (e + f * t) ^ 2 = I.sin (e + f * t) ^ 2 := by
    linear_combination -(C.sq (e + f * t))
  have e2 : P.pow (I.sin (e + f * t) ^ 2) ((n + -1) * 2⁻¹) =
      P.pow (I.sin (e + f * t) ^ 2) q * (I.sin (e + f * t) ^ 2) ^ j :=
    K.pow_eq j (pow_ne_zero 2 c0) (by rw [hq]; ring)
  have e3 : P.pow (b * I.sin (e + f * t)) n =
      P.pow (b * I.sin (e + f * t)) (2 * q) * (b * I.sin (e + f * t)) ^ (2 * j + 1) :=
    K.pow_eq _ (K.ne_zero _ _ p2) (by rw [en]; push_cast; ring)
  have e4 : P.pow b (2 * j + 1) = b ^ (2 * j + 1) := by simpa using K.pow_int b (2 * j + 1)
  rw [e1, e2, e3, e4, K.pow_add_one m (K.ne_zero _ _ p1), mul_zpow, zpow_add_one₀ c0, zpow_mul,
    zpow_ofNat]
  field_simp
  ring

theorem rule18_nondegenerate_v2fractional_real : CRule.HoldsFX rule18_nondegenerate.heads rule18_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule18_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule18_nondegenerate.heads, rule18.heads]) hE) (FunCalc.realWith E)
    (fun _ _ h => .inl (sq_pos_of_ne_zero h))
    (fun u h => show Real.cos u ^ 2 < 1 by
      have h1 := Real.sin_sq_add_cos_sq u
      have h2 : 0 < Real.sin u ^ 2 := sq_pos_of_ne_zero h
      linarith)
    (fun m hm => not_nonposInt.2 fun k hk => by
      have h1 : -1 < m := hm
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith)⟩

theorem rule19_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I) (sqd : ∀ u q : 𝕜, u ≠ 0 → P.powDefined (u ^ 2) q)
    (off : ∀ u, I.cos u ≠ 0 → Off (I.sin u ^ 2))
    (pos : ∀ m : 𝕜, I.lt (-1) m → ¬NonposInt ((1 + m) * 2⁻¹)) :
    AntiderivHoldsUnderF I P "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result := by
  intro env hcs t hF
  simp [rule19_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨ha, hf, -, hb, -, ⟨hk, j, hj⟩, hm⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ¬NonposInt ((1 + m) * 2⁻¹) := hm.elim
    (fun h => Hyp2F1Calc.not_nonposInt_of h) (pos m)
  generalize I.ext.fn "k" [(n + -1) * 2⁻¹] = k at *
  subst hj
  have hm1 : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [add_comm, h]; simp⟩
  set q := (n + -1) * 2⁻¹ + -(j : 𝕜) with hq
  have en : 2 * q = n + ((-(2 * j + 1) : ℤ) : 𝕜) := by rw [hq]; push_cast; field_simp; ring
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have ne2 : ∀ v, P.powDefined (b * I.cos (e + f * v)) n → I.cos (e + f * v) ≠ 0 := fun v hv =>
    right_ne_zero_of_mul (K.ne_zero _ _ hv)
  have c0 := ne2 t p2
  have s0 : I.sin (e + f * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ p1)
  refine ⟨⟨⟨⟨⟨⟨hk, by simpa using K.int_defined b (2 * j + 1) hb⟩, hk,
    hF2.mono fun v hv => K.defined_of_eq _ hv en⟩, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨hk, hF2.mono fun v hv => sqd _ _ (ne2 v hv)⟩,
    hF2.mono fun v hv => .inl ⟨⟨⟨ha, hf⟩, hm1⟩, A.ne_zero _ _ (sqd _ _ (ne2 v hv))⟩⟩,
    hF2.mono fun v hv => .inr ⟨by ring, hB, .inl (off _ (ne2 v hv))⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt (fun v => I.sin (e + f * v)) (I.cos (e + f * t) * f) t := (C.sin _).comp t hl
  have dc : HasDerivAt (fun v => I.cos (e + f * v)) (-I.sin (e + f * t) * f) t := (C.cos _).comp t hl
  have d1 := K.hasDerivAt_comp' (f := fun v => b * I.cos (e + f * v)) (p := 2 * q)
    (K.defined_of_eq _ p2 en) (dc.const_mul b)
  have d2 := K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) (p := m + 1)
    (K.defined_add_one p1) (ds.const_mul a)
  have d3 := K.hasDerivAt_comp' (f := fun v => I.cos (e + f * v) ^ 2) (p := q) (sqd _ _ c0)
    (dc.fun_pow 2)
  have n3 := A.ne_zero _ _ (sqd _ q c0)
  have h := (H.mul_left_symm (a := (1 + -n) * 2⁻¹) (b := (1 + m) * 2⁻¹) (c := (3 + m) * 2⁻¹)
    (p := (n + -1) * 2⁻¹) (ρ := (2 * f * I.cos (e + f * t) * (I.sin (e + f * t))⁻¹))
    (y := fun v => P.pow (b * I.cos (e + f * v)) (2 * q) * P.pow (a * I.sin (e + f * v)) (m + 1) *
      (P.pow (I.cos (e + f * v) ^ 2) q)⁻¹) (z := fun v => I.sin (e + f * v) ^ 2) hB (by ring)
    (by ring) (off _ c0) (((d1.fun_mul d2).fun_mul (d3.fun_inv n3)).congr_deriv (by
      push_cast
      field_simp
      ring)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).const_mul
        ((P.pow b (2 * j + 1) * ((m + 1)⁻¹ * (f⁻¹ * a⁻¹))))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have e1 : 1 - I.sin (e + f * t) ^ 2 = I.cos (e + f * t) ^ 2 := by
    linear_combination -(C.sq (e + f * t))
  have e2 : P.pow (I.cos (e + f * t) ^ 2) ((n + -1) * 2⁻¹) =
      P.pow (I.cos (e + f * t) ^ 2) q * (I.cos (e + f * t) ^ 2) ^ j :=
    K.pow_eq j (pow_ne_zero 2 c0) (by rw [hq]; ring)
  have e3 : P.pow (b * I.cos (e + f * t)) n =
      P.pow (b * I.cos (e + f * t)) (2 * q) * (b * I.cos (e + f * t)) ^ (2 * j + 1) :=
    K.pow_eq _ (K.ne_zero _ _ p2) (by rw [en]; push_cast; ring)
  have e4 : P.pow b (2 * j + 1) = b ^ (2 * j + 1) := by simpa using K.pow_int b (2 * j + 1)
  rw [e1, e2, e3, e4, K.pow_add_one m (K.ne_zero _ _ p1), mul_zpow, zpow_add_one₀ c0, zpow_mul,
    zpow_ofNat]
  field_simp
  ring

theorem rule19_nondegenerate_v2fractional_real : CRule.HoldsFX rule19_nondegenerate.heads rule19_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule19_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule19_nondegenerate.heads, rule19.heads]) hE) (FunCalc.realWith E)
    (fun _ _ h => .inl (sq_pos_of_ne_zero h))
    (fun u h => show Real.sin u ^ 2 < 1 by
      have h1 := Real.sin_sq_add_cos_sq u
      have h2 : 0 < Real.cos u ^ 2 := sq_pos_of_ne_zero h
      linarith)
    (fun m hm => not_nonposInt.2 fun k hk => by
      have h1 : -1 < m := hm
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith)⟩

end

end OSR.Rubi.S4_1_0_1
