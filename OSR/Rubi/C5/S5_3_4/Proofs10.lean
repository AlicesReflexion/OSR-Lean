module

public import OSR.Rubi.C5.S5_3_4.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.SqrtRatio
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md)

Products with `(d + e x²)^(-1/2)` whose integrals have `√(1 + u) / √(1 - u)` with `u = i c x`. -/

namespace OSR.Rubi.S5_3_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜} {i : 𝕜}

/-- RUBI 5.3.4 #17, in any interpretation with these laws. -/
theorem rule23_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (R : SqrtRatioCalc I Lis DLis i)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = i ∧ I.ext.headDefined ⟨"nums1", "i"⟩ []) :
    AntiderivHoldsUnderF I P "x" rule23.conditions rule23.body rule23.result := by
  intro env hcs t hF
  simp [rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, K.pow_neg_one,
    K.pow_two, hi.1, hi.2] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨ha, hr, hq⟩ := hF
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := i * c) K hd (by
    linear_combination he + c ^ 2 * d * R.i_sq) hr hq
  have key : ∀ v, I.root (1 + i * c * v) 2 * (I.root (1 + -(i * c * v)) 2)⁻¹ =
      sqrtRatio I (i * c * v) := fun v => rfl
  have h1 := ho.mono fun _ h => h.1.1
  have h2 := ho.mono fun _ h => h.2.1
  have h3 : ∀ᶠ v in 𝓝 t, ¬I.root (1 + -(i * c * v)) 2 = 0 ∨
      P.powDefined (I.root (1 + -(i * c * v)) 2) (-1) := ho.mono fun _ h => .inl h.2.2
  have key' : ∀ v, i * I.root (1 + i * c * v) 2 * (I.root (1 + -(i * c * v)) 2)⁻¹ =
      i * sqrtRatio I (i * c * v) := fun v => by rw [mul_assoc, key]
  simp only [key, key'] at *
  have h4 := ho.mono fun _ h => (R.arctan _ h).1
  have h5 := ho.mono fun _ h => (R.arctan _ h).2.2.1
  have h6 := ho.mono fun _ h => (R.arctan _ h).2.2.2.1
  have hk : ¬c = 0 ∧ ¬I.root d 2 = 0 ∨ P.powDefined (c * I.root d 2) (-1) := .inl ⟨hc, r2⟩
  obtain ⟨H1, H2⟩ := R.arctan_deriv pl ic two_ne_zero ho.self_of_nhds
  have H3 : HasDerivAt (fun v => I.arctan (c * v)) (c * (1 - (i * c * t) ^ 2)⁻¹) t :=
    ((R.arctan_at (c * t) (by rw [← mul_assoc]; exact ho.self_of_nhds)).comp t
      linear_deriv).congr_deriv (by
      rw [show 1 - (i * c * t) ^ 2 = 1 + (c * t) ^ 2 by linear_combination -(c * t) ^ 2 * R.i_sq,
        mul_comm])
  refine ⟨by repeat' apply And.intro
             all_goals first | assumption, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul
    (-(2 * i * ((I.root d 2)⁻¹ * c⁻¹)))).fun_add
    (H2.const_mul (i * b * ((I.root d 2)⁻¹ * c⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv (I.root d 2)]
  generalize (1 - (i * c * t) ^ 2)⁻¹ = W
  generalize (I.root (1 + i * c * t) 2 * I.root (1 + -(i * c * t)) 2)⁻¹ = V
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (-(i ^ 2 * (a + b * I.arctan (c * t)) * (I.root d 2)⁻¹ * V) -
    2 * i * (I.root d 2)⁻¹ * b * W * I.arctan (sqrtRatio I (i * c * t)) * (1 + i ^ 2)) * hcc -
    (2 * i * (I.root d 2)⁻¹ * b * W * I.arctan (sqrtRatio I (i * c * t)) +
      (a + b * I.arctan (c * t)) * (I.root d 2)⁻¹ * V) * R.i_sq

/-- RUBI 5.3.4 #17, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads, Heads.polyLog, Heads.imaginaryUnit],
    fun E hE => by
      have pl := PolyLogCalc.complex (hE.single (by simp [rule23.heads]))
      exact rule23_holdsF (PowerCalc.complexWith E) (invCalc_complexWith E) pl
        (.complex E pl rfl)
        (imaginaryUnit_complex (by simp [rule23.heads]) hE)⟩

end

end OSR.Rubi.S5_3_4
