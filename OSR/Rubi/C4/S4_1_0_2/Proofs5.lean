module

public import OSR.Rubi.C4.S4_1_0_2.Stated4
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (a sec u)^m (b tan u)^n du` over ℝ: `z = sin² u` and `1 - z = cos² u`, which is not `0` where the
integrand is defined.  Over ℂ `cos² u` can be on the cut of its power in the result. -/

namespace OSR.Rubi.S4_1_0_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule30_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I) (sqd : ∀ u q : 𝕜, u ≠ 0 → P.powDefined (u ^ 2) q)
    (off : ∀ u, I.cos u ≠ 0 → Off (I.sin u ^ 2)) :
    AntiderivHoldsUnderF I P "x" rule30.conditions rule30.body rule30.result := by
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hn, -, ha, hf, -, hb, -⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ¬NonposInt ((n + 1) * 2⁻¹) := Hyp2F1Calc.not_nonposInt_of fun k hk => hn (k - 1) (by
    push_cast; rw [← hk]; field_simp; ring)
  have hn1 : n + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  obtain ⟨⟨hF1, hF2⟩, hF3, hF4⟩ := hF
  have p1 := hF2.self_of_nhds
  have p2 := hF4.self_of_nhds
  have ne2 : ∀ v, I.tanDefined (e + f * v) → I.cos (e + f * v) ≠ 0 := fun v hv => C.tan_ne _ hv
  have c0 := ne2 t hF3.self_of_nhds
  have s0 : I.sin (e + f * t) ≠ 0 := by
    have := right_ne_zero_of_mul (K.ne_zero _ _ p2)
    rw [C.tan_eq] at this
    exact left_ne_zero_of_mul this
  refine ⟨⟨⟨⟨⟨⟨hF1, hF2⟩, hF3, hF4.mono fun v hv => K.defined_add_one hv⟩,
    hF3.mono fun v hv => sqd _ _ (ne2 v hv)⟩, .inl ⟨⟨hb, hf⟩, hn1⟩⟩,
    hF3.mono fun v hv => .inr ⟨by ring, hB, .inl (off _ (ne2 v hv))⟩⟩, ?_⟩
  simp only [C.tan_eq, C.sec_eq] at p1 p2 ⊢
  have hl : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt (fun v => I.sin (e + f * v)) (I.cos (e + f * t) * f) t := (C.sin _).comp t hl
  have dc : HasDerivAt (fun v => I.cos (e + f * v)) (-I.sin (e + f * t) * f) t := (C.cos _).comp t hl
  have d1 := K.hasDerivAt_comp' (f := fun v => a * (I.cos (e + f * v))⁻¹) (p := m) p1
    ((dc.fun_inv c0).const_mul a)
  have d2 := K.hasDerivAt_comp' (f := fun v => b * (I.sin (e + f * v) * (I.cos (e + f * v))⁻¹))
    (p := n + 1) (K.defined_add_one p2) ((ds.fun_mul (dc.fun_inv c0)).const_mul b)
  have d3 := K.hasDerivAt_comp' (f := fun v => I.cos (e + f * v) ^ 2) (p := (m + n + 1) * 2⁻¹)
    (sqd _ _ c0) (dc.fun_pow 2)
  have hsc := C.sq (e + f * t)
  have h := (H.mul_left_symm (a := (m + n + 1) * 2⁻¹) (b := (n + 1) * 2⁻¹) (c := (n + 3) * 2⁻¹)
    (p := -((m + n + 1) * 2⁻¹)) (ρ := 2 * f * I.cos (e + f * t) * (I.sin (e + f * t))⁻¹)
    (y := fun v => P.pow (a * (I.cos (e + f * v))⁻¹) m *
      P.pow (b * (I.sin (e + f * v) * (I.cos (e + f * v))⁻¹)) (n + 1) *
      P.pow (I.cos (e + f * v) ^ 2) ((m + n + 1) * 2⁻¹)) (z := fun v => I.sin (e + f * v) ^ 2) hB
    (by ring) rfl (off _ c0) (((d1.fun_mul d2).fun_mul d3).congr_deriv (by
      push_cast
      field_simp
      ring)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).mul_const
        ((n + 1)⁻¹ * (f⁻¹ * b⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have e1 : 1 - I.sin (e + f * t) ^ 2 = I.cos (e + f * t) ^ 2 := by linear_combination -hsc
  have e2 : P.pow (I.cos (e + f * t) ^ 2) ((m + n + 1) * 2⁻¹) *
      P.pow (I.cos (e + f * t) ^ 2) (-((m + n + 1) * 2⁻¹)) = 1 := by
    rw [← (A.add _ _ _ (sqd _ _ c0) (sqd _ _ c0)).2, add_neg_cancel]
    simpa using K.pow_int (I.cos (e + f * t) ^ 2) 0
  rw [e1, K.pow_add_one n (K.ne_zero _ _ p2)]
  generalize P.pow (I.cos (e + f * t) ^ 2) ((m + n + 1) * 2⁻¹) = X at *
  generalize P.pow (I.cos (e + f * t) ^ 2) (-((m + n + 1) * 2⁻¹)) = Y at *
  generalize P.pow (a * (I.cos (e + f * t))⁻¹) m = Z at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W at *
  field_simp
  linear_combination Z * W * e2

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule30_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule30.heads]) hE) (FunCalc.realWith E)
    (fun _ _ h => .inl (sq_pos_of_ne_zero h))
    (fun u h => show Real.sin u ^ 2 < 1 by
      have h1 := Real.sin_sq_add_cos_sq u
      have h2 : 0 < Real.cos u ^ 2 := sq_pos_of_ne_zero h
      linarith)⟩

end

end OSR.Rubi.S4_1_0_2
