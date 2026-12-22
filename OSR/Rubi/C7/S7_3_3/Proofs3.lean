module

public import OSR.Rubi.C7.S7_3_3.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLogArctanh
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: proofs (core v2 layout, docs/core-v2.md)

`(a + b arctanh (c x))^p / (d + e x)` for `p = 2` and `p = 3`. -/

namespace OSR.Rubi.S7_3_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- What the condition `c² d² > e²` gives where `arctanh (c x)` is defined. -/
def ShiftedDomain (I : Interp 𝕜) (D : Set 𝕜) : Prop :=
  ∀ c d e x, I.lt (e ^ 2) (c ^ 2 * d ^ 2) → I.fnDefined .arctanh (c * x) →
    (c * d + e ≠ 0 ∧ c * d - e ≠ 0) ∧ 1 + c * x ≠ 0 ∧
      (I.lnDefined (2 * (1 + c * x)⁻¹) ∧ 1 + -(2 * (1 + c * x)⁻¹) ∈ D) ∧
      I.lnDefined (2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹)) ∧
        1 + -(2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹)) ∈ D

theorem shiftedDomain_real (E : Ext ℝ) :
    ShiftedDomain (Interp.real.withExt E) {x | x < 1} := fun c d e x h h1 => by
  have h : e ^ 2 < c ^ 2 * d ^ 2 := h
  obtain ⟨h1, h2⟩ : -1 < c * x ∧ c * x < 1 := h1
  obtain ⟨h3, h4, h5, h6⟩ := real_shifted_arg h h1 h2
  exact ⟨⟨h3, h4⟩, by linarith, ⟨h5, show _ < _ by linarith⟩, h6, show _ < _ by linarith⟩

/-- RUBI 7.3.1 #13 with the added condition, in any interpretation with these laws. -/
theorem rule5_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (hs : ShiftedDomain I DLis)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
      rule5_nondegenerate.result := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨-, -, hc, -, he, hlt⟩ := hcs
  obtain ⟨ha, hq⟩ := hF
  have hh := ha.mono fun v h => hs c d e v hlt h
  obtain ⟨⟨m1, m2⟩, n1, ⟨l1, j1⟩, l2, j2⟩ := hh.self_of_nhds
  have n2 : 1 - c * t ≠ 0 := fun h => ic.arctanh_ne _ ha.self_of_nhds (by
    linear_combination (1 + c * t) * h)
  refine ⟨?_, ?_⟩
  · have g1 : ∀ᶠ v in 𝓝 t, ¬1 + c * v = 0 ∨ P.powDefined (1 + c * v) (-1) :=
      hh.mono fun _ h => .inl h.2.1
    have g2 := hh.mono fun _ h => h.2.2.1.1
    have g3 := hh.mono fun _ h => h.2.2.1.2
    have g4 := hh.mono fun _ h => h.2.2.2.1
    have g5 := hh.mono fun _ h => h.2.2.2.2
    have g6 : ∀ᶠ v in 𝓝 t, ¬c * d + e = 0 ∧ ¬1 + c * v = 0 ∨
        P.powDefined ((c * d + e) * (1 + c * v)) (-1) := hh.mono fun _ h => .inl ⟨m1, h.2.1⟩
    repeat' apply And.intro
    all_goals first | assumption | exact .inl he
  have hA : HasDerivAt (fun v => a + b * I.fn .arctanh (c * v)) (b * (c * (1 - (c * t) ^ 2)⁻¹)) t :=
    (((arctanh_mul ic ha.self_of_nhds).2.const_mul b).const_add a).congr_deriv (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (c * t) ^ 2) by ring, inv_neg]; ring)
  have e0 : ∀ v, 2 * c * (1 + 0 * v) * ((1 + c * v)⁻¹ * (c * 1 + 0)⁻¹) = 2 * (1 + c * v)⁻¹ :=
    fun v => by
      simp only [mul_one, zero_mul, add_zero]
      linear_combination 2 * (1 + c * v)⁻¹ * mul_inv_cancel₀ hc
  obtain ⟨k1, k2, k3⟩ := shifted_arg (d := 1) (e := 0) hln n1 n2 (by simpa using hc)
    (by simpa using hc) (by rw [e0]; exact l1)
  simp only [e0] at k1 k2 k3
  obtain ⟨k4, k5, k6⟩ := shifted_arg hln n1 n2 m1 m2 l2
  have e2 : ∀ z : 𝕜, 1 - (1 + -z) = z := fun z => by ring
  have H1 := pl.arctanh_sq hA j1 k1 k2 (by rw [e2]) k3
  have H2 := pl.arctanh_sq hA j2 k4 k5 (by rw [e2]) k6
  refine (((H1.fun_sub H2).mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · have h1 : e * e⁻¹ = 1 := mul_inv_cancel₀ he
    linear_combination (a + b * I.fn .arctanh (c * t)) ^ 2 * (d + e * t)⁻¹ * h1
  · ring

/-- RUBI 7.3.1 #13 with the added condition, over ℝ. -/
theorem rule5_nondegenerate_v2fractional_real : CRule.HoldsFX rule5_nondegenerate.heads
    rule5_nondegenerate .real :=
  ⟨by simp [Supported, rule5_nondegenerate.heads, rule5.heads, Heads.polyLog],
    fun E hE => rule5_nondegenerate_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule5_nondegenerate.heads, rule5.heads])))
      (shiftedDomain_real E)
      fun z hz => ⟨(show 0 < z from hz).ne', Real.hasDerivAt_log (show 0 < z from hz).ne'⟩⟩

/-- RUBI 7.3.1 #15 with the added condition, in any interpretation with these laws. -/
theorem rule7_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (hs : ShiftedDomain I DLis)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivHoldsUnderF I P "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
      rule7_nondegenerate.result := by
  intro env hcs t hF
  have pow3 : ∀ x, P.pow x 3 = x ^ 3 := fun x => by
    have := K.pow_int x 3
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rule7_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, pow3] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨-, -, hc, -, he, hlt⟩ := hcs
  obtain ⟨ha, hq⟩ := hF
  have hh := ha.mono fun v h => hs c d e v hlt h
  obtain ⟨⟨m1, m2⟩, n1, ⟨l1, j1⟩, l2, j2⟩ := hh.self_of_nhds
  have n2 : 1 - c * t ≠ 0 := fun h => ic.arctanh_ne _ ha.self_of_nhds (by
    linear_combination (1 + c * t) * h)
  refine ⟨?_, ?_⟩
  · have g1 : ∀ᶠ v in 𝓝 t, ¬1 + c * v = 0 ∨ P.powDefined (1 + c * v) (-1) :=
      hh.mono fun _ h => .inl h.2.1
    have g2 := hh.mono fun _ h => h.2.2.1.1
    have g3 := hh.mono fun _ h => h.2.2.1.2
    have g4 := hh.mono fun _ h => h.2.2.2.1
    have g5 := hh.mono fun _ h => h.2.2.2.2
    have g6 : ∀ᶠ v in 𝓝 t, ¬c * d + e = 0 ∧ ¬1 + c * v = 0 ∨
        P.powDefined ((c * d + e) * (1 + c * v)) (-1) := hh.mono fun _ h => .inl ⟨m1, h.2.1⟩
    repeat' apply And.intro
    all_goals first | assumption | exact .inl he
  have hA : HasDerivAt (fun v => a + b * I.fn .arctanh (c * v)) (b * (c * (1 - (c * t) ^ 2)⁻¹)) t :=
    (((arctanh_mul ic ha.self_of_nhds).2.const_mul b).const_add a).congr_deriv (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (c * t) ^ 2) by ring, inv_neg]; ring)
  have e0 : ∀ v, 2 * c * (1 + 0 * v) * ((1 + c * v)⁻¹ * (c * 1 + 0)⁻¹) = 2 * (1 + c * v)⁻¹ :=
    fun v => by
      simp only [mul_one, zero_mul, add_zero]
      linear_combination 2 * (1 + c * v)⁻¹ * mul_inv_cancel₀ hc
  obtain ⟨k1, k2, k3⟩ := shifted_arg (d := 1) (e := 0) hln n1 n2 (by simpa using hc)
    (by simpa using hc) (by rw [e0]; exact l1)
  simp only [e0] at k1 k2 k3
  obtain ⟨k4, k5, k6⟩ := shifted_arg hln n1 n2 m1 m2 l2
  have e2 : ∀ z : 𝕜, 1 - (1 + -z) = z := fun z => by ring
  have H1 := pl.arctanh_cube hA j1 k1 k2 (by rw [e2]) k3
  have H2 := pl.arctanh_cube hA j2 k4 k5 (by rw [e2]) k6
  refine (((H1.fun_sub H2).mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · have h1 : e * e⁻¹ = 1 := mul_inv_cancel₀ he
    linear_combination (a + b * I.fn .arctanh (c * t)) ^ 3 * (d + e * t)⁻¹ * h1
  · ring

/-- RUBI 7.3.1 #15 with the added condition, over ℝ. -/
theorem rule7_nondegenerate_v2fractional_real : CRule.HoldsFX rule7_nondegenerate.heads
    rule7_nondegenerate .real :=
  ⟨by simp [Supported, rule7_nondegenerate.heads, rule7.heads, Heads.polyLog],
    fun E hE => rule7_nondegenerate_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule7_nondegenerate.heads, rule7.heads])))
      (shiftedDomain_real E)
      fun z hz => ⟨(show 0 < z from hz).ne', Real.hasDerivAt_log (show 0 < z from hz).ne'⟩⟩

end

end OSR.Rubi.S7_3_3
