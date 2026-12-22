module

public import OSR.Rubi.C1.S1_1_1_3.Stated3
public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md)

The elliptic rules with three square roots of linear functions.  With `κ = -b/d`,
`c + d x = c' (1 - w²)` and `e + f x = a' (1 - m w²)` for `w = √(a + b x)/(√c' √κ)`,
`c' = (b c - a d)/b`, and `a' = (b e - a f)/b`; all three constants are positive.  In the rules
with `√(b x)`, `a = 0`. -/

namespace OSR.Rubi.S1_1_1_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rule39_holdsF [CompleteSpace 𝕜] (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsE I E DE)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" rule39.conditions rule39.body rule39.result := by
  intro env hcs t hF
  simp [rule39, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hc, ha, ⟨-, hk⟩, f0, b0, d0⟩ := hcs
  have hk := hk.resolve_right (by simp [b0, d0])
  obtain ⟨s1, ⟨x1, r1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (b * v) 2 * I.root (c + d * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul hv.2)
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) := s1.eventually_nhds.mono fun v hv => by
    have hd : HasStrictDerivAt (fun v => e + f * v) f v := by
      simpa using ((hasStrictDerivAt_id v).const_mul f).const_add e
    exact ⟨hv.self_of_nhds, R.radicand_ne (f := fun v => e + f * v) hd f0 hv⟩
  have hX : HasDerivAt (fun v => b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b)
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have q2 : ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹) ^ 2 = -(d * b⁻¹) * (c)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinE_sqrt R Rt (m := c * f * (e⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹))
    (fun v => by rw [q2]; field_simp; ring) (fun v => by rw [q2]; field_simp; ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨A1, .inl b0⟩, .inl d0, Q1⟩, ⟨⟨⟨x1, ⟨C1, .inl d0, Q1⟩, .inl ⟨C2, Q2⟩⟩, g1⟩,
    .inl ⟨d0, A0⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  field_simp

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨ellipticE_supported_real, fun E hE => rule39_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsE.real hE) InvCalc.real.root⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule39_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsE.complex hE) InvCalc.complex.root⟩

theorem listRule36_holdsF [CompleteSpace 𝕜] (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsE I E DE)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" listRule36.conditions listRule36.body listRule36.result := by
  intro env hcs t hF
  simp [listRule36, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, hc, ha, ⟨-, hk⟩, f0, b0, d0⟩ := hcs
  have hk := hk.resolve_right (by simp [b0, d0])
  obtain ⟨s1, ⟨x1, r1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (b * v) 2 * I.root (c + d * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul hv.2)
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) := s1.eventually_nhds.mono fun v hv => by
    have hd : HasStrictDerivAt (fun v => e + f * v) f v := by
      simpa using ((hasStrictDerivAt_id v).const_mul f).const_add e
    exact ⟨hv.self_of_nhds, R.radicand_ne (f := fun v => e + f * v) hd f0 hv⟩
  have hX : HasDerivAt (fun v => b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b)
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have q2 : ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹) ^ 2 = -(d * b⁻¹) * (c)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinE_sqrt R Rt (m := c * f * (e⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹))
    (fun v => by rw [q2]; field_simp; ring) (fun v => by rw [q2]; field_simp; ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨A1, .inl b0⟩, .inl d0, Q1⟩, ⟨⟨⟨x1, ⟨C1, .inl d0, Q1⟩, .inl ⟨C2, Q2⟩⟩, g1⟩,
    .inl ⟨d0, A0⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  field_simp

theorem listRule36_v2fractional_real : CRule.HoldsFX listRule36.heads listRule36 .real :=
  ⟨ellipticE_supported_real, fun E hE => listRule36_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsE.real hE) InvCalc.real.root⟩

theorem listRule36_v2fractional_complex : CRule.HoldsFX listRule36.heads listRule36 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => listRule36_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsE.complex hE) InvCalc.complex.root⟩

theorem rule46_nondegenerate_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" rule46_nondegenerate.conditions rule46_nondegenerate.body rule46_nondegenerate.result := by
  intro env hcs t hF
  simp [rule46_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hc, ha, -, b0, d0, f0, -, hk⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b)
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have q2 : ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹) ^ 2 = -(d * b⁻¹) * (c)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinF_sqrt R Rt (m := c * f * (e⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹))
    (fun v => by rw [q2]; field_simp; ring) (fun v => by rw [q2]; field_simp; ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨A1, .inl ⟨b0, A2⟩⟩, .inl d0, Q1⟩, ⟨⟨⟨x1, ⟨C1, .inl d0, Q1⟩, .inl ⟨C2, Q2⟩⟩, g1⟩,
    .inl ⟨d0, A0⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  field_simp

theorem rule46_nondegenerate_v2fractional_real : CRule.HoldsFX rule46_nondegenerate.heads rule46_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => rule46_nondegenerate_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root⟩

theorem rule46_nondegenerate_v2fractional_complex : CRule.HoldsFX rule46_nondegenerate.heads rule46_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule46_nondegenerate_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root⟩

theorem rule47_nondegenerate_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" rule47_nondegenerate.conditions rule47_nondegenerate.body rule47_nondegenerate.result := by
  intro env hcs t hF
  simp [rule47_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hc, ha, -, b0, d0, f0, -, hk⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b)
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have q2 : ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹) ^ 2 = -(d * b⁻¹) * (c)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinF_sqrt R Rt (m := c * f * (e⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹))
    (fun v => by rw [q2]; field_simp; ring) (fun v => by rw [q2]; field_simp; ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨A1, .inl ⟨b0, A2⟩⟩, .inl d0, Q1⟩, ⟨⟨⟨x1, ⟨C1, .inl d0, Q1⟩, .inl ⟨C2, Q2⟩⟩, g1⟩,
    .inl ⟨d0, A0⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  field_simp

theorem rule47_nondegenerate_v2fractional_real : CRule.HoldsFX rule47_nondegenerate.heads rule47_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => rule47_nondegenerate_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root⟩

theorem rule47_nondegenerate_v2fractional_complex : CRule.HoldsFX rule47_nondegenerate.heads rule47_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule47_nondegenerate_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root⟩

theorem listRule41_nondegenerate_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" listRule41_nondegenerate.conditions listRule41_nondegenerate.body listRule41_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule41_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hc, ha, -, b0, d0, f0, -, hk⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b)
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have q2 : ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹) ^ 2 = -(d * b⁻¹) * (c)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinF_sqrt R Rt (m := c * f * (e⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹))
    (fun v => by rw [q2]; field_simp; ring) (fun v => by rw [q2]; field_simp; ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨A1, .inl ⟨b0, A2⟩⟩, .inl d0, Q1⟩, ⟨⟨⟨x1, ⟨C1, .inl d0, Q1⟩, .inl ⟨C2, Q2⟩⟩, g1⟩,
    .inl ⟨d0, A0⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  field_simp

theorem listRule41_nondegenerate_v2fractional_real : CRule.HoldsFX listRule41_nondegenerate.heads listRule41_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => listRule41_nondegenerate_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root⟩

theorem listRule41_nondegenerate_v2fractional_complex : CRule.HoldsFX listRule41_nondegenerate.heads listRule41_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => listRule41_nondegenerate_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root⟩

theorem listRule42_nondegenerate_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" listRule42_nondegenerate.conditions listRule42_nondegenerate.body listRule42_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule42_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hc, ha, -, b0, d0, f0, -, hk⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b)
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have q2 : ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹) ^ 2 = -(d * b⁻¹) * (c)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinF_sqrt R Rt (m := c * f * (e⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹))
    (fun v => by rw [q2]; field_simp; ring) (fun v => by rw [q2]; field_simp; ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨A1, .inl ⟨b0, A2⟩⟩, .inl d0, Q1⟩, ⟨⟨⟨x1, ⟨C1, .inl d0, Q1⟩, .inl ⟨C2, Q2⟩⟩, g1⟩,
    .inl ⟨d0, A0⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  field_simp

theorem listRule42_nondegenerate_v2fractional_real : CRule.HoldsFX listRule42_nondegenerate.heads listRule42_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => listRule42_nondegenerate_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root⟩

theorem listRule42_nondegenerate_v2fractional_complex : CRule.HoldsFX listRule42_nondegenerate.heads listRule42_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => listRule42_nondegenerate_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root⟩

theorem rule44_holdsF [CompleteSpace 𝕜] (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsE I E DE)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" rule44.conditions rule44.body rule44.result := by
  intro env hcs t hF
  simp [rule44, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hc⟩, ⟨-, ha⟩, ⟨-, hk⟩, f0, a0, b0, c0, d0⟩ := hcs
  have ha : I.lt 0 ((b * e + -(a * f)) * b⁻¹) := by simpa [mul_comm] using S.inv _ ha
  have hc : I.lt 0 ((b * c + -(a * d)) * b⁻¹) := by simpa [mul_comm] using S.inv _ hc
  have n1 : b * c + -(a * d) ≠ 0 := fun h => (R.pos _ hc).2 (by rw [h, zero_mul])
  have hk := hk.resolve_right (by
    rintro (h | h)
    · exact n1 (by linear_combination -h)
    · exact d0 h)
  have hk : I.lt 0 (-(b * d⁻¹)) := by
    have := S.mul _ _ hk (S.inv _ hc)
    rwa [show (a * d + -(b * c)) * d⁻¹ * ((b * c + -(a * d)) * b⁻¹)⁻¹ = -(b * d⁻¹) by
      field_simp; ring] at this
  obtain ⟨s1, ⟨x1, r1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul hv.2)
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) := s1.eventually_nhds.mono fun v hv => by
    have hd : HasStrictDerivAt (fun v => e + f * v) f v := by
      simpa using ((hasStrictDerivAt_id v).const_mul f).const_add e
    exact ⟨hv.self_of_nhds, R.radicand_ne (f := fun v => e + f * v) hd f0 hv⟩
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have n1 : b * c + -(a * d) ≠ 0 := fun h => C0 (by rw [h, zero_mul])
  have n2 : b * e + -(a * f) ≠ 0 := fun h => A0 (by rw [h, zero_mul])
  have e1 : (a * d + -(b * c)) * d⁻¹ = (b * c + -(a * d)) * b⁻¹ * -(b * d⁻¹) := by field_simp; ring
  have e2 : (a * f + -(b * e)) * d⁻¹ = (b * e + -(a * f)) * b⁻¹ * -(b * d⁻¹) := by field_simp; ring
  obtain ⟨k1, k2⟩ := R.pos _ (S.mul _ _ hc hk)
  obtain ⟨k3, k4⟩ := R.pos _ (S.mul _ _ ha hk)
  have k5 := (R.mul _ _ hc k1).2
  have k6 := (R.mul _ _ ha k3).2
  rw [e1, e2, k5, k6, mul_inv_rev]
  have q2 : ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹) ^ 2 = -(d * b⁻¹) * ((b * c + -(a * d)) * b⁻¹)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinE_sqrt R Rt (m := f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹))
    (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨.inl b0, .inl d0, k3⟩, ⟨⟨⟨x1, ⟨.inl d0, k1⟩, .inl (mul_ne_zero C2 Q2)⟩, g1⟩,
    .inl ⟨d0, n2⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  generalize I.root ((b * e + -(a * f)) * b⁻¹) 2 = A at *
  generalize I.root ((b * c + -(a * d)) * b⁻¹) 2 = D at *
  field_simp

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨ellipticE_supported_real, fun E hE => rule44_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsE.real hE) InvCalc.real.root⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule44_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsE.complex hE) InvCalc.complex.root⟩

theorem listRule39_holdsF [CompleteSpace 𝕜] (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsE I E DE)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" listRule39.conditions listRule39.body listRule39.result := by
  intro env hcs t hF
  simp [listRule39, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hc⟩, ⟨-, ha⟩, ⟨-, hk⟩, f0, a0, b0, c0, d0⟩ := hcs
  have ha : I.lt 0 ((b * e + -(a * f)) * b⁻¹) := by simpa [mul_comm] using S.inv _ ha
  have hc : I.lt 0 ((b * c + -(a * d)) * b⁻¹) := by simpa [mul_comm] using S.inv _ hc
  have n1 : b * c + -(a * d) ≠ 0 := fun h => (R.pos _ hc).2 (by rw [h, zero_mul])
  have hk := hk.resolve_right (by
    rintro (h | h)
    · exact n1 (by linear_combination -h)
    · exact d0 h)
  have hk : I.lt 0 (-(b * d⁻¹)) := by
    have := S.mul _ _ hk (S.inv _ hc)
    rwa [show (a * d + -(b * c)) * d⁻¹ * ((b * c + -(a * d)) * b⁻¹)⁻¹ = -(b * d⁻¹) by
      field_simp; ring] at this
  obtain ⟨s1, ⟨x1, r1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul hv.2)
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) := s1.eventually_nhds.mono fun v hv => by
    have hd : HasStrictDerivAt (fun v => e + f * v) f v := by
      simpa using ((hasStrictDerivAt_id v).const_mul f).const_add e
    exact ⟨hv.self_of_nhds, R.radicand_ne (f := fun v => e + f * v) hd f0 hv⟩
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have n1 : b * c + -(a * d) ≠ 0 := fun h => C0 (by rw [h, zero_mul])
  have n2 : b * e + -(a * f) ≠ 0 := fun h => A0 (by rw [h, zero_mul])
  have e1 : (a * d + -(b * c)) * d⁻¹ = (b * c + -(a * d)) * b⁻¹ * -(b * d⁻¹) := by field_simp; ring
  have e2 : (a * f + -(b * e)) * d⁻¹ = (b * e + -(a * f)) * b⁻¹ * -(b * d⁻¹) := by field_simp; ring
  obtain ⟨k1, k2⟩ := R.pos _ (S.mul _ _ hc hk)
  obtain ⟨k3, k4⟩ := R.pos _ (S.mul _ _ ha hk)
  have k5 := (R.mul _ _ hc k1).2
  have k6 := (R.mul _ _ ha k3).2
  rw [e1, e2, k5, k6, mul_inv_rev]
  have q2 : ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹) ^ 2 = -(d * b⁻¹) * ((b * c + -(a * d)) * b⁻¹)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinE_sqrt R Rt (m := f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹))
    (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨.inl b0, .inl d0, k3⟩, ⟨⟨⟨x1, ⟨.inl d0, k1⟩, .inl (mul_ne_zero C2 Q2)⟩, g1⟩,
    .inl ⟨d0, n2⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  generalize I.root ((b * e + -(a * f)) * b⁻¹) 2 = A at *
  generalize I.root ((b * c + -(a * d)) * b⁻¹) 2 = D at *
  field_simp

theorem listRule39_v2fractional_real : CRule.HoldsFX listRule39.heads listRule39 .real :=
  ⟨ellipticE_supported_real, fun E hE => listRule39_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsE.real hE) InvCalc.real.root⟩

theorem listRule39_v2fractional_complex : CRule.HoldsFX listRule39.heads listRule39 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => listRule39_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsE.complex hE) InvCalc.complex.root⟩

theorem rule51_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" rule51.conditions rule51.body rule51.result := by
  intro env hcs t hF
  simp [rule51, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hc⟩, ⟨-, ha⟩, ⟨-, hk⟩, a0, b0, c0, d0, e0, f0⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have n1 : b * c + -(a * d) ≠ 0 := fun h => C0 (by rw [h, zero_mul])
  have n2 : b * e + -(a * f) ≠ 0 := fun h => A0 (by rw [h, zero_mul])
  have q2 : ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * (I.root (-(b * d⁻¹)) 2)⁻¹) ^ 2 = -(d * b⁻¹) * ((b * c + -(a * d)) * b⁻¹)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinF_sqrt R Rt (m := f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * (I.root (-(b * d⁻¹)) 2)⁻¹))
    (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨.inl d0, Q1⟩, ⟨.inl b0, A1⟩, .inl ⟨b0, A2⟩⟩,
    ⟨⟨⟨x1, ⟨⟨.inl d0, Q1⟩, .inl b0, C1⟩, .inl ⟨Q2, C2⟩⟩, g1⟩, .inl ⟨d0, n2⟩⟩, g2⟩,
    (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  generalize I.root ((b * e + -(a * f)) * b⁻¹) 2 = A at *
  generalize I.root ((b * c + -(a * d)) * b⁻¹) 2 = D at *
  field_simp

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨ellipticF_supported_real, fun E hE => rule51_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule51_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root⟩

theorem listRule45_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" listRule45.conditions listRule45.body listRule45.result := by
  intro env hcs t hF
  simp [listRule45, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hc⟩, ⟨-, ha⟩, ⟨-, hk⟩, a0, b0, c0, d0, e0, f0⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have n1 : b * c + -(a * d) ≠ 0 := fun h => C0 (by rw [h, zero_mul])
  have n2 : b * e + -(a * f) ≠ 0 := fun h => A0 (by rw [h, zero_mul])
  have q2 : ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * (I.root (-(b * d⁻¹)) 2)⁻¹) ^ 2 = -(d * b⁻¹) * ((b * c + -(a * d)) * b⁻¹)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinF_sqrt R Rt (m := f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * (I.root (-(b * d⁻¹)) 2)⁻¹))
    (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨.inl d0, Q1⟩, ⟨.inl b0, A1⟩, .inl ⟨b0, A2⟩⟩,
    ⟨⟨⟨x1, ⟨⟨.inl d0, Q1⟩, .inl b0, C1⟩, .inl ⟨Q2, C2⟩⟩, g1⟩, .inl ⟨d0, n2⟩⟩, g2⟩,
    (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  generalize I.root ((b * e + -(a * f)) * b⁻¹) 2 = A at *
  generalize I.root ((b * c + -(a * d)) * b⁻¹) 2 = D at *
  field_simp

theorem listRule45_v2fractional_real : CRule.HoldsFX listRule45.heads listRule45 .real :=
  ⟨ellipticF_supported_real, fun E hE => listRule45_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root⟩

theorem listRule45_v2fractional_complex : CRule.HoldsFX listRule45.heads listRule45 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => listRule45_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root⟩

theorem rule52_nondegenerate_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" rule52_nondegenerate.conditions rule52_nondegenerate.body rule52_nondegenerate.result := by
  intro env hcs t hF
  simp [rule52_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hc⟩, ⟨-, ha⟩, -, a0, b0, c0, d0, e0, f0, -, hk⟩ := hcs
  have ha : I.lt 0 ((b * e + -(a * f)) * b⁻¹) := by simpa [mul_comm] using S.inv _ ha
  have hc : I.lt 0 ((b * c + -(a * d)) * b⁻¹) := by simpa [mul_comm] using S.inv _ hc
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have n1 : b * c + -(a * d) ≠ 0 := fun h => C0 (by rw [h, zero_mul])
  have n2 : b * e + -(a * f) ≠ 0 := fun h => A0 (by rw [h, zero_mul])
  have q2 : ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * (I.root (-(b * d⁻¹)) 2)⁻¹) ^ 2 = -(d * b⁻¹) * ((b * c + -(a * d)) * b⁻¹)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinF_sqrt R Rt (m := f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * (I.root (-(b * d⁻¹)) 2)⁻¹))
    (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨.inl d0, Q1⟩, ⟨.inl b0, A1⟩, .inl ⟨b0, A2⟩⟩,
    ⟨⟨⟨x1, ⟨⟨.inl d0, Q1⟩, .inl b0, C1⟩, .inl ⟨Q2, C2⟩⟩, g1⟩, .inl ⟨d0, n2⟩⟩, g2⟩,
    (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  generalize I.root ((b * e + -(a * f)) * b⁻¹) 2 = A at *
  generalize I.root ((b * c + -(a * d)) * b⁻¹) 2 = D at *
  field_simp

theorem rule52_nondegenerate_v2fractional_real : CRule.HoldsFX rule52_nondegenerate.heads rule52_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => rule52_nondegenerate_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root⟩

theorem rule52_nondegenerate_v2fractional_complex : CRule.HoldsFX rule52_nondegenerate.heads rule52_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule52_nondegenerate_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root⟩

theorem listRule46_nondegenerate_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivHoldsUnderF I P "x" listRule46_nondegenerate.conditions listRule46_nondegenerate.body listRule46_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule46_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hc⟩, ⟨-, ha⟩, -, a0, b0, c0, d0, e0, f0, -, hk⟩ := hcs
  have ha : I.lt 0 ((b * e + -(a * f)) * b⁻¹) := by simpa [mul_comm] using S.inv _ ha
  have hc : I.lt 0 ((b * c + -(a * d)) * b⁻¹) := by simpa [mul_comm] using S.inv _ hc
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  obtain ⟨A1, A0⟩ := RootOK.of_pos R ha
  obtain ⟨C1, C0⟩ := RootOK.of_pos R hc
  obtain ⟨Q1, Q0⟩ := RootOK.of_pos R hk
  have A2 := R.root_ne A1 A0
  have C2 := R.root_ne C1 C0
  have Q2 := R.root_ne Q1 Q0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have n1 : b * c + -(a * d) ≠ 0 := fun h => C0 (by rw [h, zero_mul])
  have n2 : b * e + -(a * f) ≠ 0 := fun h => A0 (by rw [h, zero_mul])
  have q2 : ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * (I.root (-(b * d⁻¹)) 2)⁻¹) ^ 2 = -(d * b⁻¹) * ((b * c + -(a * d)) * b⁻¹)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.arcsinF_sqrt R Rt (m := f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * (I.root (-(b * d⁻¹)) 2)⁻¹))
    (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) (fun v => by 
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      try rw [← hD]
      try rw [← hE]
      ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨.inl d0, Q1⟩, ⟨.inl b0, A1⟩, .inl ⟨b0, A2⟩⟩,
    ⟨⟨⟨x1, ⟨⟨.inl d0, Q1⟩, .inl b0, C1⟩, .inl ⟨Q2, C2⟩⟩, g1⟩, .inl ⟨d0, n2⟩⟩, g2⟩,
    (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  generalize I.root ((b * e + -(a * f)) * b⁻¹) 2 = A at *
  generalize I.root ((b * c + -(a * d)) * b⁻¹) 2 = D at *
  field_simp

theorem listRule46_nondegenerate_v2fractional_real : CRule.HoldsFX listRule46_nondegenerate.heads listRule46_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => listRule46_nondegenerate_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root⟩

theorem listRule46_nondegenerate_v2fractional_complex : CRule.HoldsFX listRule46_nondegenerate.heads listRule46_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => listRule46_nondegenerate_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root⟩

theorem rule49_nondegenerate_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (Q : RootSub I)
    : AntiderivHoldsUnderF I P "x" rule49_nondegenerate.conditions rule49_nondegenerate.body rule49_nondegenerate.result := by
  intro env hcs t hF
  simp [rule49_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hd⟩, ⟨-, hf⟩, ⟨-, hc⟩, ⟨-, he⟩, a0, b0, c0, d0, e0, f0, n2⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 :=
    h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have he : I.lt 0 ((a * f + -(b * e)) * f⁻¹) := by
    have := S.mul _ _ (S.sub _ _ (he.resolve_right fun h => n2 (by rw [← h]; field_simp; ring)))
      (S.inv _ hf)
    rwa [show (a * f * b⁻¹ - e) * (f * b⁻¹)⁻¹ = (a * f + -(b * e)) * f⁻¹ by field_simp; ring] at this
  obtain ⟨D1, D0⟩ := RootOK.of_pos R he
  have D2 := R.root_ne D1 D0
  have D3 := R.sq _ D1
  have hf' := S.inv _ hf
  have hd' := S.inv _ hd
  obtain ⟨M1, M0⟩ := R.pos _ hf'
  obtain ⟨N1, N0⟩ := R.pos _ hd'
  have M2 := R.root_ne M1 M0
  have N2 := R.root_ne N1 N0
  have hdf := S.mul _ _ hd hf'
  have edf : d * b⁻¹ * (f * b⁻¹)⁻¹ = d * f⁻¹ := by field_simp
  rw [edf] at hdf
  obtain ⟨L1, L0⟩ := R.pos _ hdf
  have L2 := R.root_ne L1 L0
  have e1 : I.root (f * b⁻¹)⁻¹ 2 = I.root (d * b⁻¹)⁻¹ 2 * I.root (d * f⁻¹) 2 := by
    have h : (f * b⁻¹)⁻¹ = (d * b⁻¹)⁻¹ * (d * f⁻¹) := by field_simp
    rw [h] at M1 ⊢
    exact (R.mul _ _ hd' M1).2
  have N3 := R.sq _ N1
  -- `1 - w² = (b/f) (e + f x)/(a + b x)` and `1 - m w² = (b/d) (c + d x)/(a + b x)`
  have h1 : ∀ᶠ v in 𝓝 t, RootOK I (1 - (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) ∧
      I.root (1 - (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) 2 =
        I.root (f * b⁻¹)⁻¹ 2 * I.root (e + f * v) 2 * (I.root (a + b * v) 2)⁻¹ := by
    filter_upwards [x2, s2] with v hx hs
    obtain ⟨k1, k2⟩ := RootOK.mul R S hf' hs
    have k3 : (f * b⁻¹)⁻¹ * (e + f * v) = a + b * v - (a * f + -(b * e)) * f⁻¹ := by field_simp; ring
    rw [k3] at k1 k2
    rw [mul_pow, inv_pow, D3, R.sq _ hx.1, ← k2]
    exact Q _ _ he hx k1
  have h2 : ∀ᶠ v in 𝓝 t, RootOK I (1 - (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) ∧
      I.root (1 - (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) 2 =
        I.root (d * b⁻¹)⁻¹ 2 * I.root (c + d * v) 2 * (I.root (a + b * v) 2)⁻¹ := by
    filter_upwards [x2, r2] with v hx hs
    obtain ⟨k1, k2⟩ := RootOK.mul R S hd' hs
    have hX := hx.2
    have k4 : (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        ((a * f + -(b * e)) * f⁻¹ * (a + b * v)⁻¹) = (a - b * c * d⁻¹) * (a + b * v)⁻¹ := by
      rw [show a * f + -(b * e) = -(b * e + -(a * f)) by ring]
      generalize b * e + -(a * f) = E at n2 ⊢
      field_simp; ring
    rw [mul_pow, inv_pow, D3, R.sq _ hx.1, k4, ← k2]
    rcases hc with hc | hc
    · have h3 : I.lt 0 (a - b * c * d⁻¹) := by
        have := S.mul _ _ (S.sub _ _ hc) hd'
        rwa [show (a * d * b⁻¹ - c) * (d * b⁻¹)⁻¹ = a - b * c * d⁻¹ by field_simp] at this
      have k3 : (d * b⁻¹)⁻¹ * (c + d * v) = a + b * v - (a - b * c * d⁻¹) := by field_simp; ring
      rw [k3] at k1 ⊢
      exact Q _ _ h3 hx k1
    · have h3 : a - b * c * d⁻¹ = 0 := by rw [← hc]; field_simp; ring
      have k3 : (d * b⁻¹)⁻¹ * (c + d * v) = a + b * v := by rw [← hc]; field_simp
      rw [h3, k3, zero_mul, sub_zero, R.root_one, mul_inv_cancel₀ (hx.ne R)]
      exact ⟨RootOK.of_pos R R.one_pos, rfl⟩
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have x3 := x2.self_of_nhds
  have dX : HasDerivAt (fun v => I.root (a + b * v) 2) (2⁻¹ * (I.root (a + b * t) 2)⁻¹ * b) t :=
    HasDerivAt.comp (h := fun v => a + b * v) (h₂ := fun w => I.root w 2) t (Rt _ x3.1 x3.2) hX
  obtain ⟨g1, g2, g3⟩ := C.arcsinF (h1.mono fun v h => h.1) (h2.mono fun v h => h.1)
    ((dX.fun_inv (x3.ne R)).const_mul _)
  refine ⟨⟨⟨⟨.inl f0, L1⟩, ⟨.inl f0, D1⟩, .inl ⟨d0, D2⟩⟩,
    ⟨⟨⟨⟨.inl f0, D1⟩, x1, x2.mono fun v h => .inl (h.ne R)⟩, g1⟩, .inl ⟨d0, n2⟩⟩, g2⟩,
    (g3.const_mul _).neg.congr_deriv ?_⟩
  rw [h1.self_of_nhds.2, h2.self_of_nhds.2, e1]
  have z1 := x3.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  have := R.two_ne
  have N4 : I.root (d * b⁻¹)⁻¹ 2 ^ 2 * d = b := by rw [N3]; field_simp
  generalize I.root (d * b⁻¹)⁻¹ 2 = N at *
  generalize I.root (d * f⁻¹) 2 = L at *
  generalize I.root ((a * f + -(b * e)) * f⁻¹) 2 = D at *
  field_simp
  rw [show d * N ^ 2 = b by linear_combination N4]

theorem rule49_nondegenerate_v2fractional_real : CRule.HoldsFX rule49_nondegenerate.heads rule49_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => rule49_nondegenerate_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root (RootSub.real E)⟩

theorem rule49_nondegenerate_v2fractional_complex : CRule.HoldsFX rule49_nondegenerate.heads rule49_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule49_nondegenerate_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root (RootSub.complex E)⟩

theorem listRule44_nondegenerate_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (S : PosCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (Q : RootSub I)
    : AntiderivHoldsUnderF I P "x" listRule44_nondegenerate.conditions listRule44_nondegenerate.body listRule44_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule44_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hd⟩, ⟨-, hf⟩, ⟨-, hc⟩, ⟨-, he⟩, a0, b0, c0, d0, e0, f0, n2⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 :=
    h0.mono fun v hv => K.ne_of_closed_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_ne R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, RootOK I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_ne R hv.1 (right_ne_zero_of_mul hv.2)
  have he : I.lt 0 ((a * f + -(b * e)) * f⁻¹) := by
    have := S.mul _ _ (S.sub _ _ (he.resolve_right fun h => n2 (by rw [← h]; field_simp; ring)))
      (S.inv _ hf)
    rwa [show (a * f * b⁻¹ - e) * (f * b⁻¹)⁻¹ = (a * f + -(b * e)) * f⁻¹ by field_simp; ring] at this
  obtain ⟨D1, D0⟩ := RootOK.of_pos R he
  have D2 := R.root_ne D1 D0
  have D3 := R.sq _ D1
  have hf' := S.inv _ hf
  have hd' := S.inv _ hd
  obtain ⟨M1, M0⟩ := R.pos _ hf'
  obtain ⟨N1, N0⟩ := R.pos _ hd'
  have M2 := R.root_ne M1 M0
  have N2 := R.root_ne N1 N0
  have hdf := S.mul _ _ hd hf'
  have edf : d * b⁻¹ * (f * b⁻¹)⁻¹ = d * f⁻¹ := by field_simp
  rw [edf] at hdf
  obtain ⟨L1, L0⟩ := R.pos _ hdf
  have L2 := R.root_ne L1 L0
  have e1 : I.root (f * b⁻¹)⁻¹ 2 = I.root (d * b⁻¹)⁻¹ 2 * I.root (d * f⁻¹) 2 := by
    have h : (f * b⁻¹)⁻¹ = (d * b⁻¹)⁻¹ * (d * f⁻¹) := by field_simp
    rw [h] at M1 ⊢
    exact (R.mul _ _ hd' M1).2
  have N3 := R.sq _ N1
  -- `1 - w² = (b/f) (e + f x)/(a + b x)` and `1 - m w² = (b/d) (c + d x)/(a + b x)`
  have h1 : ∀ᶠ v in 𝓝 t, RootOK I (1 - (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) ∧
      I.root (1 - (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) 2 =
        I.root (f * b⁻¹)⁻¹ 2 * I.root (e + f * v) 2 * (I.root (a + b * v) 2)⁻¹ := by
    filter_upwards [x2, s2] with v hx hs
    obtain ⟨k1, k2⟩ := RootOK.mul R S hf' hs
    have k3 : (f * b⁻¹)⁻¹ * (e + f * v) = a + b * v - (a * f + -(b * e)) * f⁻¹ := by field_simp; ring
    rw [k3] at k1 k2
    rw [mul_pow, inv_pow, D3, R.sq _ hx.1, ← k2]
    exact Q _ _ he hx k1
  have h2 : ∀ᶠ v in 𝓝 t, RootOK I (1 - (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) ∧
      I.root (1 - (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) 2 =
        I.root (d * b⁻¹)⁻¹ 2 * I.root (c + d * v) 2 * (I.root (a + b * v) 2)⁻¹ := by
    filter_upwards [x2, r2] with v hx hs
    obtain ⟨k1, k2⟩ := RootOK.mul R S hd' hs
    have hX := hx.2
    have k4 : (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        ((a * f + -(b * e)) * f⁻¹ * (a + b * v)⁻¹) = (a - b * c * d⁻¹) * (a + b * v)⁻¹ := by
      rw [show a * f + -(b * e) = -(b * e + -(a * f)) by ring]
      generalize b * e + -(a * f) = E at n2 ⊢
      field_simp; ring
    rw [mul_pow, inv_pow, D3, R.sq _ hx.1, k4, ← k2]
    rcases hc with hc | hc
    · have h3 : I.lt 0 (a - b * c * d⁻¹) := by
        have := S.mul _ _ (S.sub _ _ hc) hd'
        rwa [show (a * d * b⁻¹ - c) * (d * b⁻¹)⁻¹ = a - b * c * d⁻¹ by field_simp] at this
      have k3 : (d * b⁻¹)⁻¹ * (c + d * v) = a + b * v - (a - b * c * d⁻¹) := by field_simp; ring
      rw [k3] at k1 ⊢
      exact Q _ _ h3 hx k1
    · have h3 : a - b * c * d⁻¹ = 0 := by rw [← hc]; field_simp; ring
      have k3 : (d * b⁻¹)⁻¹ * (c + d * v) = a + b * v := by rw [← hc]; field_simp
      rw [h3, k3, zero_mul, sub_zero, R.root_one, mul_inv_cancel₀ (hx.ne R)]
      exact ⟨RootOK.of_pos R R.one_pos, rfl⟩
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have x3 := x2.self_of_nhds
  have dX : HasDerivAt (fun v => I.root (a + b * v) 2) (2⁻¹ * (I.root (a + b * t) 2)⁻¹ * b) t :=
    HasDerivAt.comp (h := fun v => a + b * v) (h₂ := fun w => I.root w 2) t (Rt _ x3.1 x3.2) hX
  obtain ⟨g1, g2, g3⟩ := C.arcsinF (h1.mono fun v h => h.1) (h2.mono fun v h => h.1)
    ((dX.fun_inv (x3.ne R)).const_mul _)
  refine ⟨⟨⟨⟨.inl f0, L1⟩, ⟨.inl f0, D1⟩, .inl ⟨d0, D2⟩⟩,
    ⟨⟨⟨⟨.inl f0, D1⟩, x1, x2.mono fun v h => .inl (h.ne R)⟩, g1⟩, .inl ⟨d0, n2⟩⟩, g2⟩,
    (g3.const_mul _).neg.congr_deriv ?_⟩
  rw [h1.self_of_nhds.2, h2.self_of_nhds.2, e1]
  have z1 := x3.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  have := R.two_ne
  have N4 : I.root (d * b⁻¹)⁻¹ 2 ^ 2 * d = b := by rw [N3]; field_simp
  generalize I.root (d * b⁻¹)⁻¹ 2 = N at *
  generalize I.root (d * f⁻¹) 2 = L at *
  generalize I.root ((a * f + -(b * e)) * f⁻¹) 2 = D at *
  field_simp
  rw [show d * N ^ 2 = b by linear_combination N4]

theorem listRule44_nondegenerate_v2fractional_real : CRule.HoldsFX listRule44_nondegenerate.heads listRule44_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => listRule44_nondegenerate_holdsF (PowerCalc.realWith E) (EllipticRoot.real E)
    (EllipticCalc.real E) (PosCalc.real E) (ReadsF.real hE) InvCalc.real.root (RootSub.real E)⟩

theorem listRule44_nondegenerate_v2fractional_complex : CRule.HoldsFX listRule44_nondegenerate.heads listRule44_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => listRule44_nondegenerate_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E)
    (EllipticCalc.complex E) (PosCalc.complex E) (ReadsF.complex hE) InvCalc.complex.root (RootSub.complex E)⟩

end

end OSR.Rubi.S1_1_1_3
