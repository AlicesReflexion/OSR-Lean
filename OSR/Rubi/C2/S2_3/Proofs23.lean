module

public import OSR.Rubi.C2.S2_3.Proofs21
public import OSR.Rubi.C2.S2_3.Stated6
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: `Hypergeometric2F1` off its branch cut

The argument of the function is `z = -b F ^ (e (c + d x))/a`, and `Off (1 - z)` says over ℂ that `1 - z`
is off the negative real axis. -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G₂ : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- `f ^ p/(f k) ^ p` is locally constant. -/
theorem ratio_const (K : PowerCalc I P) (A : PowerAlg I P) {f : 𝕜 → 𝕜} {f' k p t : 𝕜}
    (hf : HasDerivAt f f' t) (h1 : P.powDefined (f t) p) (h2 : P.powDefined (f t * k) p) :
    HasDerivAt (fun v => P.pow (f v) p * (P.pow (f v * k) p)⁻¹) 0 t := by
  have h3 := K.ne_zero _ _ h1
  have h4 := A.ne_zero _ _ h2
  have h5 := right_ne_zero_of_mul (K.ne_zero _ _ h2)
  refine ((deriv_pow_comp K hf h1).fun_mul ((deriv_pow_comp K (hf.mul_const k) h2).fun_inv h4)).congr_deriv ?_
  field_simp
  ring

/-- RUBI 2.3 #56 -/
theorem rule67_at (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (H : Hyp2F1Calc I P G₂ fun z => Off (1 - z)) (hOff : ∀ z, Off z → ∀ p, P.powDefined z p)
    (hpos : ∀ q, I.lt 0 q → ¬NonposInt q)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule67.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule67.body ∧
      ∀ e ∈ rule67.offCutComplex, DefinedF I P (Function.update env "x" v) e ∧
        Off (evalF I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule67.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule67.result)
        (evalF I P (Function.update env "x" t) rule67.body) t := by
  simp [rule67, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, K.pow_neg_one, I.toInt?_eq,
    -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "H" = η, env "t" = θ, env "r" = r,
    env "s" = s, env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d,
    env "p" = p at *
  obtain ⟨hp, hq, ha, hb, hd, he, h1, hG, hH⟩ := hcs
  have hX : HasExp I P F := B.of_deriv ((hasDerivAt_add_mul c d t).const_mul e) (mul_ne_zero he hd)
    (hF.mono fun v h => h.1.2.1)
  have hL := B.ln_ne _ hX.1 h1
  have hρ : d * e * I.ln F ≠ 0 := mul_ne_zero (mul_ne_zero hd he) hL
  have hN : ¬NonposInt ((g * h * I.ln G + s * θ * I.ln η) * (d * e * I.ln F)⁻¹) := by
    rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩
    · exact Hyp2F1Calc.not_nonposInt_of hq
    · exact hpos _ hq
  have hS : g * h * I.ln G + s * θ * I.ln η ≠ 0 := fun h => hN (by rw [h, zero_mul]; exact ⟨0, by simp⟩)
  have hz : ∀ v, 1 - -(b * a⁻¹ * P.pow F (e * (c + d * v))) = 1 + b * a⁻¹ * P.pow F (e * (c + d * v)) :=
    fun v => sub_neg_eq_add _ _
  have hdom : ∀ v, Off (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) → Hypergeometric2F1Domain
      (fun z => Off (1 - z)) (-p) ((g * h * I.ln G + s * θ * I.ln η) * (d * e * I.ln F)⁻¹)
      ((g * h * I.ln G + s * θ * I.ln η) * (d * e * I.ln F)⁻¹ + 1)
      (-(b * a⁻¹ * P.pow F (e * (c + d * v)))) := fun v h => .inl ⟨rfl, hN, .inl (show Off (1 - _) by rwa [hz])⟩
  have hy : ∀ v, a + b * P.pow F (e * (c + d * v)) = a * (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) :=
    fun v => by field_simp
  have deriv_exp := hX.deriv C ((hasDerivAt_add_mul c d t).const_mul e)
  have main := H.mul_left (a := -p) (p := p) (ρ := d * e * I.ln F) hN rfl (neg_neg p).symm
    (z := fun v => -(b * a⁻¹ * P.pow F (e * (c + d * v)))) (t := t)
    (by simpa only [hz] using hF.self_of_nhds.2.2)
    (((B.deriv_pow C ((hasDerivAt_add_mul f g t).const_mul h) (hF.mono fun v h => h.1.1.1)).fun_mul
      (B.deriv_pow C ((hasDerivAt_add_mul r s t).const_mul θ) (hF.mono fun v h => h.1.1.2))).congr_deriv
        (by field_simp)) ((deriv_exp.const_mul (b * a⁻¹)).fun_neg.congr_deriv (by ring))
  have hap : ∀ v, P.powDefined (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) p →
      P.powDefined (a + b * P.pow F (e * (c + d * v))) p → P.powDefined a p ∧
        P.pow (a + b * P.pow F (e * (c + d * v))) p =
          P.pow a p * P.pow (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) p := fun v h2 h3 => by
    rw [hy] at h3 ⊢
    exact A.mul_base _ _ _ (hp.imp_left id) h3 h2
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · simp [-mul_inv_rev, hL, hap v (hOff _ h.2.2 p) h.1.2.2, h.1.1, h.2.1, hG, hH, ha, hd, he, hX.1, hS, hdom v h.2.2]
  refine (main.const_mul (P.pow a p * (g * h * I.ln G + s * θ * I.ln η)⁻¹)).congr_deriv ?_ |>.congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [(hap t (hOff _ hF.self_of_nhds.2.2 p) hF.self_of_nhds.1.2.2).2, sub_neg_eq_add]
    field_simp
  · ring

theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex :=
  ⟨by simp [Supported, rule67.heads, Heads.hypergeometric2F1], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule67, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and] at hcs hF ⊢
      generalize env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d at *
      obtain ⟨-, -, ha, hb, hd, he, h1, -⟩ := hcs
      exact ⟨hF.mono fun v h => ⟨.inl ha, h.2.1⟩, varies_one_add_exp E (mul_ne_zero hb (inv_ne_zero ha)) h1
        (fun v => (hasDerivAt_add_mul c d v).const_mul e) (mul_ne_zero he hd) (hF.mono fun v h => h.2.1)⟩,
    antiderivHoldsUnderF_cutAway half_complex (rule67_at (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (FunCalc.complexWith E) (ExpBase.complex E) (.complex (by simp [rule67.heads]) hE) (fun _ h _ => .inl h)
      (fun q hq ⟨m, hm⟩ => by
        have := hq.2.2
        simp [hm] at this
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))⟩⟩

/-- RUBI 2.3 #57 -/
theorem rule68_at (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (H : Hyp2F1Calc I P G₂ fun z => Off (1 - z)) (hOff : ∀ z, Off z → ∀ p, P.powDefined z p)
    (hpos : ∀ q, I.lt 0 q → ¬NonposInt q)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule68.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule68.body ∧
      ∀ e ∈ rule68.offCutComplex, DefinedF I P (Function.update env "x" v) e ∧
        Off (evalF I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule68.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule68.result)
        (evalF I P (Function.update env "x" t) rule68.body) t := by
  simp [rule68, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, K.pow_neg_one, I.toInt?_eq,
    -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "H" = η, env "t" = θ, env "r" = r,
    env "s" = s, env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d,
    env "p" = p at *
  obtain ⟨hq, ha, hb, hd, he, h1, hG, hH⟩ := hcs
  have hX : HasExp I P F := B.of_deriv ((hasDerivAt_add_mul c d t).const_mul e) (mul_ne_zero he hd)
    (hF.mono fun v h => h.1.2.1)
  have hL := B.ln_ne _ hX.1 h1
  have hρ : d * e * I.ln F ≠ 0 := mul_ne_zero (mul_ne_zero hd he) hL
  have hN : ¬NonposInt ((g * h * I.ln G + s * θ * I.ln η) * (d * e * I.ln F)⁻¹) := by
    rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩
    · exact Hyp2F1Calc.not_nonposInt_of hq
    · exact hpos _ hq
  have hS : g * h * I.ln G + s * θ * I.ln η ≠ 0 := fun h => hN (by rw [h, zero_mul]; exact ⟨0, by simp⟩)
  have hz : ∀ v, 1 - -(b * a⁻¹ * P.pow F (e * (c + d * v))) = 1 + b * a⁻¹ * P.pow F (e * (c + d * v)) :=
    fun v => sub_neg_eq_add _ _
  have hdom : ∀ v, Off (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) → Hypergeometric2F1Domain
      (fun z => Off (1 - z)) (-p) ((g * h * I.ln G + s * θ * I.ln η) * (d * e * I.ln F)⁻¹)
      ((g * h * I.ln G + s * θ * I.ln η) * (d * e * I.ln F)⁻¹ + 1)
      (-(b * a⁻¹ * P.pow F (e * (c + d * v)))) := fun v h => .inl ⟨rfl, hN, .inl (show Off (1 - _) by rwa [hz])⟩
  have hy : ∀ v, a + b * P.pow F (e * (c + d * v)) = a * (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) :=
    fun v => by field_simp
  have deriv_exp := hX.deriv C ((hasDerivAt_add_mul c d t).const_mul e)
  have main := H.mul_left (a := -p) (p := p) (ρ := d * e * I.ln F) hN rfl (neg_neg p).symm
    (z := fun v => -(b * a⁻¹ * P.pow F (e * (c + d * v)))) (t := t)
    (by simpa only [hz] using hF.self_of_nhds.2.2)
    (((B.deriv_pow C ((hasDerivAt_add_mul f g t).const_mul h) (hF.mono fun v h => h.1.1.1)).fun_mul
      (B.deriv_pow C ((hasDerivAt_add_mul r s t).const_mul θ) (hF.mono fun v h => h.1.1.2))).congr_deriv
        (by field_simp)) ((deriv_exp.const_mul (b * a⁻¹)).fun_neg.congr_deriv (by ring))
  have hpq : ∀ v, Off (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) →
      P.powDefined ((a + b * P.pow F (e * (c + d * v))) * a⁻¹) p := fun v h2 => by
    rw [hy, mul_right_comm, mul_inv_cancel₀ ha, one_mul]
    exact hOff _ h2 p
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · simp [-mul_inv_rev, hL, hpq v h.2.2, A.ne_zero _ _ (hpq v h.2.2), h.1.1, h.1.2.1, h.1.2.2, h.2.1, hG, hH, ha, hd, he, hX.1, hS,
      hdom v h.2.2]
  have hκ := ratio_const K A ((deriv_exp.const_mul b).const_add a) hF.self_of_nhds.1.2.2
    (hpq t hF.self_of_nhds.2.2)
  refine ((hκ.fun_mul main).const_mul (g * h * I.ln G + s * θ * I.ln η)⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · have h5 := A.ne_zero _ _ (hOff _ hF.self_of_nhds.2.2 p)
    rw [show (a + b * P.pow F (e * (c + d * t))) * a⁻¹ = 1 + b * a⁻¹ * P.pow F (e * (c + d * t)) by
      field_simp, sub_neg_eq_add]
    generalize P.pow (1 + b * a⁻¹ * P.pow F (e * (c + d * t))) p = Y at *
    generalize P.pow (a + b * P.pow F (e * (c + d * t))) p = Z at *
    field_simp
    ring
  · simp only [mul_inv]
    ring

theorem rule68_v2fractional_complex : CRule.HoldsFX rule68.heads rule68 .complex :=
  ⟨by simp [Supported, rule68.heads, Heads.hypergeometric2F1], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule68, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and] at hcs hF ⊢
      generalize env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d at *
      obtain ⟨-, ha, hb, hd, he, h1, -⟩ := hcs
      exact ⟨hF.mono fun v h => ⟨.inl ha, h.2.1⟩, varies_one_add_exp E (mul_ne_zero hb (inv_ne_zero ha)) h1
        (fun v => (hasDerivAt_add_mul c d v).const_mul e) (mul_ne_zero he hd) (hF.mono fun v h => h.2.1)⟩,
    antiderivHoldsUnderF_cutAway half_complex (rule68_at (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (FunCalc.complexWith E) (ExpBase.complex E) (.complex (by simp [rule68.heads]) hE) (fun _ h _ => .inl h)
      (fun q hq ⟨m, hm⟩ => by
        have := hq.2.2
        simp [hm] at this
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))⟩⟩

end OSR.Rubi.S2_3
