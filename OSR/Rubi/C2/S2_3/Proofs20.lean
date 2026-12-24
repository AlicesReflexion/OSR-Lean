module

public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.C2.S2_3.Stated7
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: rules with a substitution -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {F' : Expr}

theorem ne_of_or (K : PowerCalc I P) {u : 𝕜} (h : ¬u = 0 ∨ P.powDefined u (-1)) : u ≠ 0 :=
  h.elim id (K.ne_zero _ _)

theorem ne_of_or₂ (K : PowerCalc I P) {u v : 𝕜}
    (h : (¬u = 0 ∧ ¬v = 0) ∨ P.powDefined (u * v) (-1)) : u * v ≠ 0 :=
  h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)

/-- The substitution `y = √(d + e x)/√(f + g x)` for a quadratic polynomial with the zeros of
`d + e x` and `f + g x`. -/
theorem two_roots (K : PowerCalc I P) (Q : RootCalc I) {A B C d e f g t : 𝕜}
    (hA : C * d * f + -(A * e * g) = 0) (hB : B * e * g + -(C * (e * f + d * g)) = 0) (hC : ¬C = 0)
    (hD : ¬e * f + -(d * g) = 0)
    (hF : ∀ᶠ v in 𝓝 t, I.rootDefined (d + e * v) 2 ∧ I.rootDefined (f + g * v) 2 ∧
      (¬A + B * v + C * v ^ 2 = 0 ∨ P.powDefined (A + B * v + C * v ^ 2) (-1))) :
    ∃ y', HasStrictDerivAt (fun v => I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹) y' t ∧ y' ≠ 0 ∧
      2 * e * g * (C * (e * f + -(d * g)))⁻¹ *
        ((I.root (d + e * t) 2 * (I.root (f + g * t) 2)⁻¹)⁻¹ * y') = (A + B * t + C * t ^ 2)⁻¹ ∧
      ∀ᶠ v in 𝓝 t, I.root (d + e * v) 2 ≠ 0 ∧ I.root (f + g * v) 2 ≠ 0 := by
  have he : e ≠ 0 := by
    rintro rfl
    have h1 : C * (d * g) = 0 := by linear_combination -hB
    exact hD (by linear_combination -((mul_eq_zero.1 h1).resolve_left hC))
  have hg : g ≠ 0 := by
    rintro rfl
    have h1 : C * (e * f) = 0 := by linear_combination -hB
    exact hD (by linear_combination ((mul_eq_zero.1 h1).resolve_left hC))
  have hq : ∀ v, C * ((d + e * v) * (f + g * v)) = e * g * (A + B * v + C * v ^ 2) := fun v => by
    linear_combination hA - v * hB
  have hr : ∀ v, I.rootDefined (d + e * v) 2 ∧ I.rootDefined (f + g * v) 2 ∧
      (¬A + B * v + C * v ^ 2 = 0 ∨ P.powDefined (A + B * v + C * v ^ 2) (-1)) →
        d + e * v ≠ 0 ∧ f + g * v ≠ 0 := fun v h => by
    have h1 : C * ((d + e * v) * (f + g * v)) ≠ 0 := by
      rw [hq]
      exact mul_ne_zero (mul_ne_zero he hg) (ne_of_or K h.2.2)
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h1)
  have hs : ∀ u, I.rootDefined u 2 → u ≠ 0 → I.root u 2 ≠ 0 := fun u h h1 h2 =>
    h1 (by rw [← Q.sq _ h, h2]; ring)
  have h0 := hF.self_of_nhds
  obtain ⟨hu, hw⟩ := hr t h0
  have hU := hs _ h0.1 hu
  have hW := hs _ h0.2.1 hw
  have k1 := Q.sq _ h0.1
  have k2 := Q.sq _ h0.2.1
  have s1 := strict_root Q (hF.mono fun v h => ⟨h.1, (hr v h).1⟩) (hasStrictDerivAt_affine d e t) he
  have s2 := strict_root Q (hF.mono fun v h => ⟨h.2.1, (hr v h).2⟩) (hasStrictDerivAt_affine f g t) hg
  have hy : ∀ U W : 𝕜, U ≠ 0 → W ≠ 0 → U ^ 2 = d + e * t → W ^ 2 = f + g * t →
      e * 2⁻¹ * U⁻¹ * W⁻¹ + U * (-(g * 2⁻¹ * W⁻¹) / W ^ 2) =
        (e * f + -(d * g)) / (2 * U * W ^ 3) := fun U W h1 h2 h3 h4 => by
    field_simp
    linear_combination e * h4 - g * h3
  refine ⟨_, (s1.mul (strict_inv s2 hW)).congr_deriv (hy _ _ hU hW k1 k2), div_ne_zero hD (by simp [hU, hW]), ?_,
    hF.mono fun v h => ⟨hs _ h.1 (hr v h).1, hs _ h.2.1 (hr v h).2⟩⟩
  have h1 := ne_of_or K h0.2.2
  have h2 : C * (I.root (d + e * t) 2 ^ 2 * I.root (f + g * t) 2 ^ 2) =
      e * g * (A + B * t + C * t ^ 2) := by rw [k1, k2, hq]
  have h3 : (A + B * t + C * t ^ 2)⁻¹ =
      e * g * (C * (I.root (d + e * t) 2 ^ 2 * I.root (f + g * t) 2 ^ 2))⁻¹ := by
    rw [h2]
    field_simp
  rw [h3]
  generalize e * f + -(d * g) = D at *
  field_simp

/-- RUBI 2.3 #15 -/
theorem rule17_holdsF (K : PowerCalc I P) (A : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals
      rule17.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule17, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  obtain ⟨rfl, hd, hm⟩ := hcs
  have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have key : ∀ v, P.powDefined (c + d * v) m → P.powDefined (c + d * v) (m + 1) ∧
      P.pow (c + d * v) (2 * (m + 1)) = P.pow (c + d * v) (m + 1) ^ 2 := by
    intro v hv
    have := (A.mul_int _ _ 2 (K.defined_add_one hv)).2
    refine ⟨K.defined_add_one hv, ?_⟩
    rw [show 2 * (m + 1) = (m + 1) * ((2 : ℤ) : 𝕜) by push_cast; ring, this]
    norm_cast
  have h0 := key t hF.self_of_nhds.1
  have hu := K.ne_zero _ _ h0.1
  refine ⟨fun _ => (d * (m + 1))⁻¹, _, _, strict_pow K (hasStrictDerivAt_affine c d t) h0.1, ?_,
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · have := A.ne_zero _ _ h0.1
    simp [hm1, hd, hu, this]
  · rw [h0.2, K.pow_add_one m hu]
    field_simp
  · have h2 := key v h.1
    have h3 := h.2.2
    rw [h2.2] at h3
    simp [h2.1, h3, hd, hm1]

/-- RUBI 2.3 #31 -/
theorem rule35_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals
      rule35.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule35, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h at *
  obtain ⟨hde, hf, hD⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := ne_of_or K h0.1.1
  have hd : d ≠ 0 := by
    rintro rfl
    have : c = 0 := by simpa [hf] using hde
    simp [this] at hu
  have hz : ∀ v, e + f * v = f / d * (c + d * v) := fun v => by
    field_simp
    linear_combination hde
  have hG : g + h * t ≠ 0 := right_ne_zero_of_mul (ne_of_or₂ K h0.2)
  have hx : ∀ v, c + d * v ≠ 0 → a + -(b * h * (d * g + -(c * h))⁻¹) +
      d * b * ((g + h * v) * (c + d * v)⁻¹) * (d * g + -(c * h))⁻¹ = a + b * (c + d * v)⁻¹ :=
    fun v hv => by
      generalize hE : d * g + -(c * h) = D at *
      field_simp
      rw [← hE]
      ring
  refine ⟨fun _ => -(d * (f * (d * g + -(c * h)))⁻¹), fun v => (g + h * v) * (c + d * v)⁻¹, _,
    (hasStrictDerivAt_affine g h t).mul (strict_inv (hasStrictDerivAt_affine c d t) hu), ?_,
    hasDerivAt_const _ _, ?_, ?_⟩
  · rw [show h * (c + d * t)⁻¹ + (g + h * t) * (-d / (c + d * t) ^ 2) =
      -(d * g + -(c * h)) / (c + d * t) ^ 2 by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.2 hD) (pow_ne_zero _ hu)
  · beta_reduce
    rw [hx t hu, hz]
    generalize P.pow F _ = V
    generalize hE : d * g + -(c * h) = D at *
    field_simp
    rw [← hE]
    ring
  · filter_upwards [hF] with v h1
    have h2 := ne_of_or K h1.1.1
    have h3 : g + h * v ≠ 0 := right_ne_zero_of_mul (ne_of_or₂ K h1.2)
    have h4 := h1.1.2
    simp [hx v h2, h2, h3, h4, hf, hD]

/-- RUBI 2.3 #36 -/
theorem rule40_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals
      rule40.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule40, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "j" = j at *
  obtain ⟨hdg, hh, hD⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := ne_of_or K h0.1.1
  have hd : d ≠ 0 := by
    rintro rfl
    have : c = 0 := by simpa [hh] using hdg
    simp [this] at hu
  have hz : ∀ v, g + h * v = h / d * (c + d * v) := fun v => by
    field_simp
    linear_combination hdg
  have hG : i + j * t ≠ 0 := right_ne_zero_of_mul (ne_of_or₂ K h0.2)
  have hx : ∀ v, c + d * v ≠ 0 → e + f * (b * i + -(a * j)) * (d * i + -(c * j))⁻¹ +
      (a * d + -(b * c)) * f * ((i + j * v) * (c + d * v)⁻¹) * (d * i + -(c * j))⁻¹ =
        e + f * (a + b * v) * (c + d * v)⁻¹ := fun v hv => by
      generalize hE : d * i + -(c * j) = D at *
      field_simp
      rw [← hE]
      ring
  refine ⟨fun _ => -(d * (h * (d * i + -(c * j)))⁻¹), fun v => (i + j * v) * (c + d * v)⁻¹, _,
    (hasStrictDerivAt_affine i j t).mul (strict_inv (hasStrictDerivAt_affine c d t) hu), ?_,
    hasDerivAt_const _ _, ?_, ?_⟩
  · rw [show j * (c + d * t)⁻¹ + (i + j * t) * (-d / (c + d * t) ^ 2) =
      -(d * i + -(c * j)) / (c + d * t) ^ 2 by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.2 hD) (pow_ne_zero _ hu)
  · beta_reduce
    rw [hx t hu, hz]
    generalize P.pow F _ = V
    generalize hE : d * i + -(c * j) = D at *
    field_simp
    rw [← hE]
    ring
  · filter_upwards [hF] with v h1
    have h2 := ne_of_or K h1.1.1
    have h3 : i + j * v ≠ 0 := right_ne_zero_of_mul (ne_of_or₂ K h1.2)
    have h4 := h1.1.2
    simp [hx v h2, h2, h3, h4, hh, hD]

/-- RUBI 2.3 #48 -/
theorem rule53_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P) :
    AntiderivSubstHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals
      rule53.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule53, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "p" = p at *
  obtain ⟨hd, he, hn, h1⟩ := hcs
  have hl : HasStrictDerivAt (fun v => e * (c + d * v)) (e * d) t :=
    (hasStrictDerivAt_affine c d t).const_mul e
  have h0 := hF.self_of_nhds
  have hX : HasExp I P F := B.of_deriv hl.hasDerivAt (by simp [he, hd]) (hF.mono fun _ h => h.1.1)
  have hL := B.ln_ne _ hX.1 h1
  have h2 := HasExp.ne_zero C hX (e * (c + d * t))
  have h3 := A.ne_zero _ _ h0.1.2
  refine ⟨fun _ => (d * e * n * I.ln F)⁻¹, _, _, strict_pow K (HasExp.strict C hX hl) h0.1.2,
    ?_, hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · simp [hn, h2, h3, hL, he, hd]
  · field_simp
  · simp [h, hX.1, he, hd, hn, hL]

/-- RUBI 2.3 #79 -/
theorem rule94_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P) :
    AntiderivSubstHoldsF I P "x" rule94.conditions rule94.body rule94.result rule94.integrals
      rule94.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule94, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n at *
  obtain ⟨hd, he, hn, h1⟩ := hcs
  have hl : HasStrictDerivAt (fun v => e * (c + d * v)) (e * d) t :=
    (hasStrictDerivAt_affine c d t).const_mul e
  have h0 := hF.self_of_nhds
  have hX : HasExp I P F := B.of_deriv hl.hasDerivAt (by simp [he, hd]) (hF.mono fun _ h => h.1.1)
  have hL := B.ln_ne _ hX.1 h1
  have h2 := HasExp.ne_zero C hX (e * (c + d * t))
  have h3 := A.ne_zero _ _ h0.1.2
  refine ⟨fun _ => (d * e * n * I.ln F)⁻¹, _, _, strict_pow K (HasExp.strict C hX hl) h0.1.2,
    ?_, hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · simp [hn, h2, h3, hL, he, hd]
  · field_simp
  · simp [h, hX.1, he, hd, hn, hL, A.ne_zero _ _ h.1.2]

/-- RUBI 2.3 #103 -/
theorem rule100_holdsF (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P) :
    AntiderivSubstHoldsF I P "x" rule100.conditions rule100.body rule100.result rule100.integrals
      rule100.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule100, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b at *
  obtain ⟨hb, -, h1⟩ := hcs
  have hX : HasExp I P F := B.of_deriv (hasStrictDerivAt_affine a b t).hasDerivAt hb
    (hF.mono fun _ h => h.1)
  have hL := B.ln_ne _ hX.1 h1
  have h2 := HasExp.ne_zero C hX (a + b * t)
  refine ⟨fun _ => (b * I.ln F)⁻¹, _, _, HasExp.strict C hX (hasStrictDerivAt_affine a b t), ?_,
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · simp [h2, hL, hb]
  · field_simp
  · simp [h, hX.1, hb, hL, HasExp.ne_zero C hX (a + b * v)]

/-- RUBI 2.3 #69 -/
theorem rule84_offCut (K : PowerCalc I P) (C : FunCalc I)
    (hP : ∀ u p, P.powDefined u p → I.lnDefined u → P.pow u p = I.exp (p * I.ln u))
    (O : OffCuts I P rule84.body F'
      [.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))]) :
    AntiderivSubstHoldsF I P "x" rule84.conditions F' rule84.result rule84.integrals
      rule84.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule84, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "n" = n at *
  obtain ⟨he, hn, hL⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := K.ne_zero _ _ h0.1.1.1
  have hY := deriv_ln_monomial K C h0.1.1.1 h0.2
  have hW : ∀ v, LogAt I P (c * P.pow (d + e * v) n) → P.powDefined (c * P.pow (d + e * v) n) n⁻¹ ∧
      P.pow (c * P.pow (d + e * v) n) n⁻¹ = I.exp (I.ln (c * P.pow (d + e * v) n) * n⁻¹) :=
    fun v h => h.1.2 _
  have hE := chain (C.exp _) (hY.hasDerivAt.mul_const n⁻¹)
  refine ⟨fun v => (d + e * v) * (e * n * I.exp (I.ln (c * P.pow (d + e * v) n) * n⁻¹))⁻¹, _, _, hY, ?_,
    ((hasStrictDerivAt_affine d e t).hasDerivAt.fun_mul ((hE.const_mul (e * n)).fun_inv ?_)).congr_deriv ?_,
    ?_, hF.mono fun v h => ?_⟩
  · simp [he, hn, hu]
  · simp [he, hn, C.exp_ne]
  · have := C.exp_ne (I.ln (c * P.pow (d + e * t) n) * n⁻¹)
    field_simp
    ring
  · beta_reduce
    rw [hP _ _ h0.1.2 hL]
    generalize I.ln (c * P.pow (d + e * t) n) = y
    have h1 : I.exp (a * f * I.ln F + y * n⁻¹ + b * f * I.ln F * y ^ 2) =
        I.exp (f * (a + b * y ^ 2) * I.ln F) * I.exp (y * n⁻¹) := by
      rw [← C.exp_add]
      congr 1
      ring
    rw [h1]
    have := C.exp_ne (y * n⁻¹)
    generalize I.exp (y * n⁻¹) = E at *
    field_simp
  · have h1 := hW v h.2
    have h2 := C.exp_ne (I.ln (c * P.pow (d + e * v) n) * n⁻¹)
    rw [h1.2]
    simp [h1.1, h.1.1, he, hn, hL, h2]

/-- RUBI 2.3 #70 -/
theorem rule85_offCut (K : PowerCalc I P) (C : FunCalc I)
    (hP : ∀ u p, P.powDefined u p → I.lnDefined u → P.pow u p = I.exp (p * I.ln u))
    (O : OffCuts I P rule85.body F'
      [.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))]) :
    AntiderivSubstHoldsF I P "x" rule85.conditions F' rule85.result rule85.integrals
      rule85.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule85, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  obtain ⟨heg, he, hh, hn, hL⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := K.ne_zero _ _ h0.1.2.1.1
  have hG := K.ne_zero _ _ h0.1.1
  have hGu : g + h * t = h / e * (d + e * t) := by
    field_simp
    linear_combination heg
  have hY := deriv_ln_monomial K C h0.1.2.1.1 h0.2
  have hW : ∀ v, LogAt I P (c * P.pow (d + e * v) n) →
      P.powDefined (c * P.pow (d + e * v) n) ((m + 1) * n⁻¹) ∧
        P.pow (c * P.pow (d + e * v) n) ((m + 1) * n⁻¹) =
          I.exp (I.ln (c * P.pow (d + e * v) n) * ((m + 1) * n⁻¹)) :=
    fun v h => h.1.2 _
  have hE := chain (C.exp _) (hY.hasDerivAt.mul_const ((m + 1) * n⁻¹))
  refine ⟨fun v => P.pow (g + h * v) (m + 1) *
      (h * n * I.exp (I.ln (c * P.pow (d + e * v) n) * ((m + 1) * n⁻¹)))⁻¹, _, _, hY, ?_,
    ((deriv_monomial K (K.defined_add_one h0.1.1)).fun_mul
      ((hE.const_mul (h * n)).fun_inv ?_)).congr_deriv ?_, ?_, hF.mono fun v h => ?_⟩
  · simp [he, hn, hu]
  · simp [hh, hn, C.exp_ne]
  · have := C.exp_ne (I.ln (c * P.pow (d + e * t) n) * ((m + 1) * n⁻¹))
    rw [hGu]
    field_simp
    ring
  · beta_reduce
    rw [hP _ _ h0.1.2.2 hL, K.pow_add_one _ hG]
    generalize I.ln (c * P.pow (d + e * t) n) = y
    have h1 : I.exp (a * f * I.ln F + (m + 1) * y * n⁻¹ + b * f * I.ln F * y ^ 2) =
        I.exp (f * (a + b * y ^ 2) * I.ln F) * I.exp (y * ((m + 1) * n⁻¹)) := by
      rw [← C.exp_add]
      congr 1
      ring
    rw [h1]
    have := C.exp_ne (y * ((m + 1) * n⁻¹))
    generalize I.exp (y * ((m + 1) * n⁻¹)) = E at *
    generalize P.pow (g + h * t) m = V
    rw [hGu]
    field_simp
  · have h1 := hW v h.2
    have h2 := C.exp_ne (I.ln (c * P.pow (d + e * v) n) * ((m + 1) * n⁻¹))
    rw [h1.2]
    simp [h1.1, h.1.2.1, K.defined_add_one h.1.1, hh, hn, hL, h2]

/-- RUBI 2.3 #86 -/
theorem rule108_holdsF (K : PowerCalc I P) (Q : RootCalc I) :
    AntiderivSubstHoldsF I P "x" rule108.conditions rule108.body rule108.result rule108.integrals
      rule108.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule108, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨hA, hB, hC, hD⟩ := hcs
  obtain ⟨y', hy, hy0, hk, hv⟩ := two_roots K Q hA hB hC hD (hF.mono fun _ h =>
    ⟨h.1.1.1.1, h.1.1.1.2.1, h.2⟩)
  refine ⟨fun _ => 2 * e * g * (C * (e * f + -(d * g)))⁻¹, _, y', hy, hy0, hasDerivAt_const _ _, ?_, ?_⟩
  · rw [← hk, mul_assoc c]
    ring
  · filter_upwards [hF, hv] with v h1 h2
    have h3 := h1.1.1.2
    have h4 := h1.1.2
    rw [mul_assoc c] at h3 h4
    simp [h1.1.1.1, h2, h3, h4, hC, hD]

/-- RUBI 2.3 #87 -/
theorem rule109_holdsF (K : PowerCalc I P) (Q : RootCalc I) :
    AntiderivSubstHoldsF I P "x" rule109.conditions rule109.body rule109.result rule109.integrals
      rule109.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule109, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨hA, hB, hC, hD⟩ := hcs
  obtain ⟨y', hy, hy0, hk, hv⟩ := two_roots K Q (B := 0) hA (by linear_combination -C * hB) hC hD (hF.mono fun _ h =>
    ⟨h.1.1.1.1, h.1.1.1.2.1, by simpa using h.2⟩)
  refine ⟨fun _ => 2 * e * g * (C * (e * f + -(d * g)))⁻¹, _, y', hy, hy0, hasDerivAt_const _ _, ?_, ?_⟩
  · rw [show A + C * t ^ 2 = A + 0 * t + C * t ^ 2 by ring, ← hk, mul_assoc c]
    ring
  · filter_upwards [hF, hv] with v h1 h2
    have h3 := h1.1.1.2
    have h4 := h1.1.2
    rw [mul_assoc c] at h3 h4
    simp [h1.1.1.1, h2, h3, h4, hC, hD]

/-! ### The theorems over ℝ and ℂ -/

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rule17_holdsF PowerCalc.real PowerAlg.real

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rule17_holdsF PowerCalc.complex PowerAlg.complex

theorem rule35_fractional_real : rule35.HoldsF .real :=
  rule35_holdsF PowerCalc.real

theorem rule35_fractional_complex : rule35.HoldsF .complex :=
  rule35_holdsF PowerCalc.complex

theorem rule40_fractional_real : rule40.HoldsF .real :=
  rule40_holdsF PowerCalc.real

theorem rule40_fractional_complex : rule40.HoldsF .complex :=
  rule40_holdsF PowerCalc.complex

theorem rule53_fractional_real : rule53.HoldsF .real :=
  rule53_holdsF PowerCalc.real PowerAlg.real FunCalc.real (ExpBase.real .none)

theorem rule53_fractional_complex : rule53.HoldsF .complex :=
  rule53_holdsF PowerCalc.complex PowerAlg.complex FunCalc.complex (ExpBase.complex .none)

theorem rule100_v2fractional_real : rule100.HoldsFX rule100.heads .real :=
  ⟨by simp [Supported, rule100.heads], fun E _ =>
    rule100_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (ExpBase.real E)⟩

theorem rule100_v2fractional_complex : rule100.HoldsFX rule100.heads .complex :=
  ⟨by simp [Supported, rule100.heads], fun E _ =>
    rule100_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E)⟩

theorem rule108_fractional_real : rule108.HoldsF .real :=
  rule108_holdsF PowerCalc.real (RootCalc.real .none)

theorem rule108_fractional_complex : rule108.HoldsF .complex :=
  rule108_holdsF PowerCalc.complex (RootCalc.complex .none)

theorem rule109_fractional_real : rule109.HoldsF .real :=
  rule109_holdsF PowerCalc.real (RootCalc.real .none)

theorem rule109_fractional_complex : rule109.HoldsF .complex :=
  rule109_holdsF PowerCalc.complex (RootCalc.complex .none)

theorem rule94_fractional_real : rule94.HoldsF .real :=
  rule94_holdsF PowerCalc.real PowerAlg.real FunCalc.real (ExpBase.real .none)

theorem rule94_fractional_complex : rule94.HoldsF .complex :=
  rule94_holdsF PowerCalc.complex PowerAlg.complex FunCalc.complex (ExpBase.complex .none)

theorem rule84_v2fractional_real : rule84.HoldsFX rule84.heads .real :=
  ⟨by simp [Supported, rule84.heads], fun E _ => rule84_offCut (PowerCalc.realWith E) (FunCalc.realWith E) (FunLaws.realWith E).pow_exp
    (.real E fun _ h _ he => List.mem_singleton.1 he ▸ by
      simp [rule84, DefinedF] at h
      exact h.1.1.2)⟩

theorem rule84_v2fractional_complex : rule84.HoldsFX rule84.heads .complex :=
  ⟨by simp [Supported, rule84.heads], fun E _ => ⟨cutThin_of_moves (by decide),
    rule84_offCut (PowerCalc.complexWith E) (FunCalc.complexWith E) (FunLaws.complexWith E).pow_exp (.complex E _ _)⟩⟩

theorem rule85_v2fractional_real : rule85.HoldsFX rule85.heads .real :=
  ⟨by simp [Supported, rule85.heads], fun E _ => rule85_offCut (PowerCalc.realWith E) (FunCalc.realWith E) (FunLaws.realWith E).pow_exp
    (.real E fun _ h _ he => List.mem_singleton.1 he ▸ by
      simp [rule85, DefinedF] at h
      exact h.2.1.1.2)⟩

theorem rule85_v2fractional_complex : rule85.HoldsFX rule85.heads .complex :=
  ⟨by simp [Supported, rule85.heads], fun E _ => ⟨cutThin_of_moves (by decide),
    rule85_offCut (PowerCalc.complexWith E) (FunCalc.complexWith E) (FunLaws.complexWith E).pow_exp (.complex E _ _)⟩⟩

end OSR.Rubi.S2_3
