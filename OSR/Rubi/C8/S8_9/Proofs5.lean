module

public import OSR.Rubi.C8.S8_9.Lemmas
public import OSR.Rubi.C8.S8_9.Lemmas2
public import OSR.Rubi.C8.S8_9.Stated
public import OSR.Rubi.C8.S8_9.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: proofs (core v2 layout, docs/core-v2.md)

The rules that substitute `u = a + b x`, `u = 1/x`, or `u = W(x)`, in any interpretation with the
laws of the powers and of the product logarithm; the statements over ℝ and over ℂ are instances. -/

namespace OSR.Rubi.S8_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

/-- RUBI 8.9 #3, in any interpretation with these laws. -/
theorem rule3_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivSubstHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals
        rule3.substs := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ ‹∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (k : 𝕜)›.self_of_nhds
  have e1 : b * e + -(a * f) + f * (a + b * t) = b * (e + f * t) := by ring
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb ‹∀ᶠ x in 𝓝 t, a + b * x ∈ D›
  have h2 := K.defined_affine_nhds (K.int_defined _ k (e1 ▸ mul_ne_zero hb hx))
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) ‹_›
  have h5 : P.powDefined b ((k : 𝕜) + 1) := e2 ▸ K.int_defined _ _ hb
  have h6 : ¬P.pow b ((k : 𝕜) + 1) = 0 := by rw [e2, K.pow_int]; exact zpow_ne_zero _ hb
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t affine_deriv').const_mul (P.pow b (k + 1))⁻¹).congr_deriv ?_
  rw [e1, e2, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h7 := zpow_ne_zero k hb
  field_simp

/-- RUBI 8.9 #3, over ℝ. -/
theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.productLog],
    fun E hE => rule3_holdsF (PowerCalc.realWith E)
      (ProductLogCalc.real (hE.single (by simp [rule3.heads])))⟩

/-- RUBI 8.9 #3, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.productLog],
    fun E hE => rule3_holdsF (PowerCalc.complexWith E)
      (ProductLogCalc.complex (hE.single (by simp [rule3.heads])))⟩

/-- RUBI 8.9 #6, in any interpretation with these laws. -/
theorem rule6_holdsF (K : PowerCalc I P) (R : PowerInv I P) (wc : ProductLogCalc I W D) :
    AntiderivSubstHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals
        rule6.substs := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have h4 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (c * W (a * P.pow x (-n))) p :=
    (nhds_inv h0 (hn.and ‹∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p›)).mono
      fun x h => by rw [(hi x h.1).2]; exact h.2
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 ∨ P.powDefined (x ^ 2) (-1) := h3.mono fun _ => .inl
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et]
  field_simp

/-- RUBI 8.9 #6, over ℝ. -/
theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.productLog],
    fun E hE => rule6_holdsF (PowerCalc.realWith E) (PowerInv.real E)
      (ProductLogCalc.real (hE.single (by simp [rule6.heads])))⟩

/-- RUBI 8.9 #6, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.productLog],
    fun E hE => rule6_holdsF (PowerCalc.complexWith E) (PowerInv.complex E)
      (ProductLogCalc.complex (hE.single (by simp [rule6.heads])))⟩

/-- RUBI 8.9 #10, in any interpretation with these laws. -/
theorem rule10_holdsF (K : PowerCalc I P) (R : PowerInv I P) (wc : ProductLogCalc I W D) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals
        rule10.substs := by
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have h4 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (c * W (a * P.pow x (-n))) p :=
    (nhds_inv h0 (hn.and ‹∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p›)).mono
      fun x h => by rw [(hi x h.1).2]; exact h.2
  have e2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  have h6 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x ((k : 𝕜) + 2) :=
    h3.mono fun x hx => e2 ▸ K.int_defined _ _ hx
  have h7 : ∀ x : 𝕜, x ≠ 0 → ¬P.pow x ((k : 𝕜) + 2) = 0 := fun x hx => by
    rw [e2, K.pow_int]; exact zpow_ne_zero _ hx
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬P.pow x ((k : 𝕜) + 2) = 0 ∨
      P.powDefined (P.pow x ((k : 𝕜) + 2)) (-1) := h3.mono fun x hx => .inl (h7 x hx)
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et, e2, K.pow_int, K.pow_int, inv_zpow, inv_inv, zpow_add₀ h0]
  field_simp

/-- RUBI 8.9 #10, over ℝ. -/
theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.productLog],
    fun E hE => rule10_holdsF (PowerCalc.realWith E) (PowerInv.real E)
      (ProductLogCalc.real (hE.single (by simp [rule10.heads])))⟩

/-- RUBI 8.9 #10, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.productLog],
    fun E hE => rule10_holdsF (PowerCalc.complexWith E) (PowerInv.complex E)
      (ProductLogCalc.complex (hE.single (by simp [rule10.heads])))⟩

/-- RUBI 8.9 #19, in any interpretation with these laws. -/
theorem rule19_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivSubstHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals
        rule19.substs := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "d" = d, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ ‹∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (k : 𝕜)›.self_of_nhds
  have e1 : b * e + -(a * f) + f * (a + b * t) = b * (e + f * t) := by ring
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb ‹∀ᶠ x in 𝓝 t, a + b * x ∈ D›
  have h2 := K.defined_affine_nhds (K.int_defined _ k (e1 ▸ mul_ne_zero hb hx))
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) ‹_›
  have h5 : P.powDefined b ((k : 𝕜) + 1) := e2 ▸ K.int_defined _ _ hb
  have h6 : ¬P.pow b ((k : 𝕜) + 1) = 0 := by rw [e2, K.pow_int]; exact zpow_ne_zero _ hb
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t affine_deriv').const_mul (P.pow b (k + 1))⁻¹).congr_deriv ?_
  rw [e1, e2, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h7 := zpow_ne_zero k hb
  field_simp

/-- RUBI 8.9 #19, over ℝ. -/
theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads, Heads.productLog],
    fun E hE => rule19_holdsF (PowerCalc.realWith E)
      (ProductLogCalc.real (hE.single (by simp [rule19.heads])))⟩

/-- RUBI 8.9 #19, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.productLog],
    fun E hE => rule19_holdsF (PowerCalc.complexWith E)
      (ProductLogCalc.complex (hE.single (by simp [rule19.heads])))⟩

/-- RUBI 8.9 #20, in any interpretation with these laws. -/
theorem rule20_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals
        rule20.substs := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "a" = a, env "b" = b, env "p" =
      p, env "d" = d at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hb : b ≠ 0 := ‹_›
  have hx := K.ne_zero _ _ ‹∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (k : 𝕜)›.self_of_nhds
  have e1 : b * e + -(a * f) + f * (a + b * t) = b * (e + f * t) := by ring
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have h1 : D ∈ 𝓝 (a + b * t) := nhds_affine hb ‹∀ᶠ x in 𝓝 t, a + b * x ∈ D›
  have h2 := K.defined_affine_nhds (K.int_defined _ k (e1 ▸ mul_ne_zero hb hx))
  have h3 := nhds_affine hb (Q := fun u => P.powDefined (c * W u) p) ‹_›
  have h4 := nhds_affine hb (Q := fun u => ¬d + d * W u = 0 ∨ P.powDefined (d + d * W u) (-1)) ‹_›
  have h5 : P.powDefined b ((k : 𝕜) + 1) := e2 ▸ K.int_defined _ _ hb
  have h6 : ¬P.pow b ((k : 𝕜) + 1) = 0 := by rw [e2, K.pow_int]; exact zpow_ne_zero _ hb
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.comp t affine_deriv').const_mul (P.pow b (k + 1))⁻¹).congr_deriv ?_
  rw [e1, e2, K.pow_int, K.pow_int, K.pow_int, mul_zpow, zpow_add_one₀ hb]
  have h7 := zpow_ne_zero k hb
  field_simp

/-- RUBI 8.9 #20, over ℝ. -/
theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.productLog],
    fun E hE => rule20_holdsF (PowerCalc.realWith E)
      (ProductLogCalc.real (hE.single (by simp [rule20.heads])))⟩

/-- RUBI 8.9 #20, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.productLog],
    fun E hE => rule20_holdsF (PowerCalc.complexWith E)
      (ProductLogCalc.complex (hE.single (by simp [rule20.heads])))⟩

/-- RUBI 8.9 #21, in any interpretation with these laws. -/
theorem rule21_holdsF (K : PowerCalc I P) (R : PowerInv I P) (wc : ProductLogCalc I W D) :
    AntiderivSubstHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals
        rule21.substs := by
  intro env hcs t hF
  simp [rule21, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have hd : d ≠ 0 := ‹_›
  have hw : ∀ z ∈ D, ¬d + d * W z = 0 := fun z hz => by
    rw [show d + d * W z = d * (1 + W z) by ring]
    exact mul_ne_zero hd (wc.one_add_ne z hz)
  have hw0 := hw _ hD.self_of_nhds
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 ∧ ¬d + d * W (a * P.pow x (-n)) = 0 ∨
      P.powDefined (x ^ 2 * (d + d * W (a * P.pow x (-n)))) (-1) :=
    (h3.and h2).mono fun x h => .inl ⟨h.1, hw _ h.2⟩
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et]
  field_simp

/-- RUBI 8.9 #21, over ℝ. -/
theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.productLog],
    fun E hE => rule21_holdsF (PowerCalc.realWith E) (PowerInv.real E)
      (ProductLogCalc.real (hE.single (by simp [rule21.heads])))⟩

/-- RUBI 8.9 #21, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.productLog],
    fun E hE => rule21_holdsF (PowerCalc.complexWith E) (PowerInv.complex E)
      (ProductLogCalc.complex (hE.single (by simp [rule21.heads])))⟩

/-- RUBI 8.9 #28, in any interpretation with these laws. -/
theorem rule28_holdsF (K : PowerCalc I P) (R : PowerInv I P) (wc : ProductLogCalc I W D) :
    AntiderivSubstHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals
        rule28.substs := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have h4 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (c * W (a * P.pow x (-n))) p :=
    (nhds_inv h0 (hn.and ‹∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p›)).mono
      fun x h => by rw [(hi x h.1).2]; exact h.2
  have hd : d ≠ 0 := ‹_›
  have hw : ∀ z ∈ D, ¬d + d * W z = 0 := fun z hz => by
    rw [show d + d * W z = d * (1 + W z) by ring]
    exact mul_ne_zero hd (wc.one_add_ne z hz)
  have hw0 := hw _ hD.self_of_nhds
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 ∧ ¬d + d * W (a * P.pow x (-n)) = 0 ∨
      P.powDefined (x ^ 2 * (d + d * W (a * P.pow x (-n)))) (-1) :=
    (h3.and h2).mono fun x h => .inl ⟨h.1, hw _ h.2⟩
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et]
  field_simp

/-- RUBI 8.9 #28, over ℝ. -/
theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads, Heads.productLog],
    fun E hE => rule28_holdsF (PowerCalc.realWith E) (PowerInv.real E)
      (ProductLogCalc.real (hE.single (by simp [rule28.heads])))⟩

/-- RUBI 8.9 #28, over ℂ. -/
theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads, Heads.productLog],
    fun E hE => rule28_holdsF (PowerCalc.complexWith E) (PowerInv.complex E)
      (ProductLogCalc.complex (hE.single (by simp [rule28.heads])))⟩

/-- RUBI 8.9 #34, in any interpretation with these laws. -/
theorem rule34_holdsF (K : PowerCalc I P) (R : PowerInv I P) (wc : ProductLogCalc I W D) :
    AntiderivSubstHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals
        rule34.substs := by
  intro env hcs t hF
  simp [rule34, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "a" = a, env "n" = n at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have hd : d ≠ 0 := ‹_›
  have hw : ∀ z ∈ D, ¬d + d * W z = 0 := fun z hz => by
    rw [show d + d * W z = d * (1 + W z) by ring]
    exact mul_ne_zero hd (wc.one_add_ne z hz)
  have hw0 := hw _ hD.self_of_nhds
  have e2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  have h6 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x ((k : 𝕜) + 2) :=
    h3.mono fun x hx => e2 ▸ K.int_defined _ _ hx
  have h7 : ∀ x : 𝕜, x ≠ 0 → ¬P.pow x ((k : 𝕜) + 2) = 0 := fun x hx => by
    rw [e2, K.pow_int]; exact zpow_ne_zero _ hx
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬P.pow x ((k : 𝕜) + 2) = 0 ∧ ¬d + d * W (a * P.pow x (-n)) = 0 ∨
      P.powDefined (P.pow x ((k : 𝕜) + 2) * (d + d * W (a * P.pow x (-n)))) (-1) :=
    (h3.and h2).mono fun x h => .inl ⟨h7 x h.1, hw _ h.2⟩
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et, e2, K.pow_int, K.pow_int, inv_zpow, inv_inv, zpow_add₀ h0]
  field_simp

/-- RUBI 8.9 #34, over ℝ. -/
theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.productLog],
    fun E hE => rule34_holdsF (PowerCalc.realWith E) (PowerInv.real E)
      (ProductLogCalc.real (hE.single (by simp [rule34.heads])))⟩

/-- RUBI 8.9 #34, over ℂ. -/
theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.productLog],
    fun E hE => rule34_holdsF (PowerCalc.complexWith E) (PowerInv.complex E)
      (ProductLogCalc.complex (hE.single (by simp [rule34.heads])))⟩

/-- RUBI 8.9 #43, in any interpretation with these laws. -/
theorem rule43_holdsF (K : PowerCalc I P) (R : PowerInv I P) (wc : ProductLogCalc I W D) :
    AntiderivSubstHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals
        rule43.substs := by
  intro env hcs t hF
  simp [rule43, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    wc.head, wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, m = k›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hi : ∀ x, P.powDefined x⁻¹ n → P.powDefined x (-n) ∧ P.pow x (-n) = P.pow x⁻¹ n := fun x h =>
      by
    simpa using R.inv _ _ h
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x (-n) := (nhds_inv h0 hn).mono fun x h => (hi x h).1
  have h2 : ∀ᶠ x in 𝓝 t⁻¹, a * P.pow x (-n) ∈ D := (nhds_inv h0 (hn.and hD)).mono fun x h => by
    rw [(hi x h.1).2]; exact h.2
  have h3 : ∀ᶠ x in 𝓝 t⁻¹, ¬x = 0 := isOpen_ne.mem_nhds (inv_ne_zero h0)
  have h3'' : ∀ᶠ v in 𝓝 t, v ≠ 0 := isOpen_ne.mem_nhds h0
  have h3' : ∀ᶠ v in 𝓝 t, ¬v = 0 ∨ P.powDefined v (-1) :=
    h3''.mono fun _ => .inl
  have h4 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (c * W (a * P.pow x (-n))) p :=
    (nhds_inv h0 (hn.and ‹∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p›)).mono
      fun x h => by rw [(hi x h.1).2]; exact h.2
  have hd : d ≠ 0 := ‹_›
  have hw : ∀ z ∈ D, ¬d + d * W z = 0 := fun z hz => by
    rw [show d + d * W z = d * (1 + W z) by ring]
    exact mul_ne_zero hd (wc.one_add_ne z hz)
  have hw0 := hw _ hD.self_of_nhds
  have e2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  have h6 : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined x ((k : 𝕜) + 2) :=
    h3.mono fun x hx => e2 ▸ K.int_defined _ _ hx
  have h7 : ∀ x : 𝕜, x ≠ 0 → ¬P.pow x ((k : 𝕜) + 2) = 0 := fun x hx => by
    rw [e2, K.pow_int]; exact zpow_ne_zero _ hx
  have h5 : ∀ᶠ x in 𝓝 t⁻¹, ¬P.pow x ((k : 𝕜) + 2) = 0 ∧ ¬d + d * W (a * P.pow x (-n)) = 0 ∨
      P.powDefined (P.pow x ((k : 𝕜) + 2) * (d + d * W (a * P.pow x (-n)))) (-1) :=
    (h3.and h2).mono fun x h => .inl ⟨h7 x h.1, hw _ h.2⟩
  have et := (R.inv _ _ hn.self_of_nhds).2
  refine ⟨by from_hyps, fun Φ H1 => ?_⟩
  refine (H1.comp t (hasDerivAt_inv h0)).neg.congr_deriv ?_
  rw [et, e2, K.pow_int, K.pow_int, inv_zpow, inv_inv, zpow_add₀ h0]
  field_simp

/-- RUBI 8.9 #43, over ℝ. -/
theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads, Heads.productLog],
    fun E hE => rule43_holdsF (PowerCalc.realWith E) (PowerInv.real E)
      (ProductLogCalc.real (hE.single (by simp [rule43.heads])))⟩

/-- RUBI 8.9 #43, over ℂ. -/
theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads, Heads.productLog],
    fun E hE => rule43_holdsF (PowerCalc.complexWith E) (PowerInv.complex E)
      (ProductLogCalc.complex (hE.single (by simp [rule43.heads])))⟩

/-- RUBI 8.9 #44, in any interpretation with these laws. -/
theorem rule44_holdsF (C : FunCalc I) (wc : ProductLogCalc I W D) (wo : ProductLogOpen I W D) :
    AntiderivSubstHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals
        rule44.substs := by
  intro env hcs t hF
  simp [rule44, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    wc.head, wc.dom] at hcs hF ⊢
  casesm* _ ∧ _
  have hD : D ∈ 𝓝 t := ‹_›
  have h1 : ∀ᶠ u in 𝓝 (W t), I.ext.fnDefined "u" [u] := by
    rw [← wo.map_nhds _ (mem_of_mem_nhds hD)]; exact ‹∀ᶠ x in 𝓝 t, I.ext.fnDefined "u" [W x]›
  refine ⟨⟨hD, h1⟩, fun Φ H => (H.comp t (wo.deriv _ (mem_of_mem_nhds hD))).congr_deriv ?_⟩
  have hw1 := wc.one_add_ne _ (mem_of_mem_nhds hD)
  have hX := C.exp_ne (W t)
  field_simp
  ring

/-- RUBI 8.9 #44, over ℝ. -/
theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads, Heads.productLog],
    fun E hE => rule44_holdsF (FunCalc.realWith E)
      (ProductLogCalc.real (hE.single (by simp [rule44.heads])))
      (ProductLogOpen.real E)⟩

/-- RUBI 8.9 #44, over ℂ. -/
theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads, Heads.productLog],
    fun E hE => rule44_holdsF (FunCalc.complexWith E)
      (ProductLogCalc.complex (hE.single (by simp [rule44.heads])))
      (ProductLogOpen.complex E)⟩

end

end OSR.Rubi.S8_9
