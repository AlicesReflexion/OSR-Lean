module

public import OSR.Rubi.C2.S2_3.ProofsConstantFactor
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.C2.S2_3.Stated11
public import OSR.Rubi.C2.S2_3.Stated7
public import OSR.Rubi.C2.S2_3.StatedConstantFactor
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: the square of a logarithm in the exponent

With `L = ln (c (d + e x)^n)`, the exponent `f (a + b L)²` is `a² f + b² f L² + 2 a b f L`, so
`F^(f (a + b L)²)` is `F^(a² f + b² f L²)` times the power `2 a b f ln F` of `c (d + e x)^n`. -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {F' : Expr}

/-- `F` has a logarithm where `F^(f g(x)²)` is defined and `g` is not constant. -/
theorem hasExp_of_sq (B : ExpBase I P) {F f t : 𝕜} {g g' : 𝕜 → 𝕜} (hf : f ≠ 0)
    (hg : ∀ᶠ v in 𝓝 t, HasDerivAt g (g' v) v ∧ g' v ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined F (f * g v ^ 2)) : HasExp I P F := by
  have h0 := hg.self_of_nhds
  have h1 : ∀ᶠ v in 𝓝[≠] t, g v ≠ 0 := h0.1.eventually_ne h0.2
  obtain ⟨v, h1, h2, h3⟩ := (h1.and (nhdsWithin_le_nhds
    (hg.and (eventually_eventually_nhds.2 h)))).exists
  exact B.of_deriv ((h2.1.fun_pow 2).const_mul f) (by simp [hf, h1, h2.2]) h3

section
variable {F a b c d e f n t : 𝕜}

/-- The part of the power that is a power of `c (d + e x)^n`. -/
theorem sq_split (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (he : e ≠ 0) (hn : n ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, P.powDefined (d + e * v) n ∧ LogAt I P (c * P.pow (d + e * v) n) ∧
      P.powDefined F (f * (a + b * I.ln (c * P.pow (d + e * v) n)) ^ 2)) :
    ∀ᶠ v in 𝓝 t,
      P.powDefined F (a ^ 2 * f + b ^ 2 * f * I.ln (c * P.pow (d + e * v) n) ^ 2) ∧
      P.powDefined (c * P.pow (d + e * v) n) (2 * a * b * f * I.ln F) ∧
      P.pow F (f * (a + b * I.ln (c * P.pow (d + e * v) n)) ^ 2) =
        P.pow (c * P.pow (d + e * v) n) (2 * a * b * f * I.ln F) *
          P.pow F (a ^ 2 * f + b ^ 2 * f * I.ln (c * P.pow (d + e * v) n) ^ 2) := by
  have key : HasExp I P F ∨ ∀ y : 𝕜, a ^ 2 * f + b ^ 2 * f * y ^ 2 = f * (a + b * y) ^ 2 ∧
      2 * a * b * f * I.ln F = 0 := by
    by_cases hb : b = 0
    · exact .inr fun y => by simp [hb]; ring
    by_cases hf : f = 0
    · exact .inr fun y => by simp [hf]
    refine .inl (hasExp_of_sq B (g := fun v => a + b * I.ln (c * P.pow (d + e * v) n))
      (g' := fun v => b * (n * e / (d + e * v))) hf (hF.mono fun v h => ⟨?_, ?_⟩)
      (hF.mono fun _ h => h.2.2))
    · exact ((deriv_ln_monomial K C h.1 h.2.1).hasDerivAt.const_mul b).const_add a
    · have := K.ne_zero _ _ h.1
      simp [*]
  refine hF.mono fun v h => ?_
  have hW := h.2.1.1.2 (2 * a * b * f * I.ln F)
  rcases key with hX | hq
  · refine ⟨(hX.2 _).1, hW.1, ?_⟩
    rw [(hX.2 _).2, (hX.2 _).2, hW.2, ← C.exp_add]
    congr 1
    ring
  · obtain ⟨h1, h2⟩ := hq (I.ln (c * P.pow (d + e * v) n))
    refine ⟨h1 ▸ h.2.2, hW.1, ?_⟩
    have h3 : I.exp 0 = 1 := by
      have := C.exp_add 0 0
      rw [add_zero] at this
      exact (mul_right_cancel₀ (C.exp_ne 0) (by rw [one_mul]; exact this)).symm
    rw [h1, hW.2, h2, mul_zero, h3, one_mul]

/-- `(c (d + e x)^n)^s (d + e x)^(-n s)` is locally constant. -/
theorem deriv_weight (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) {s p : 𝕜}
    (h : P.powDefined (d + e * t) n) (hW : LogAt I P (c * P.pow (d + e * t) n))
    (hp : P.powDefined (d + e * t) p) (hs : p = n * s) :
    HasDerivAt (fun v => P.pow (c * P.pow (d + e * v) n) s * (P.pow (d + e * v) p)⁻¹) 0 t := by
  have h1 := A.ne_zero _ _ hp
  have h2 := K.ne_zero _ _ hp
  have h3 := hW.ne_zero C
  have h4 := left_ne_zero_of_mul h3
  have h5 := right_ne_zero_of_mul h3
  refine ((deriv_pow_comp K ((deriv_monomial K h).const_mul c) (hW.1.2 s).1).fun_mul
    ((deriv_monomial K hp).fun_inv h1)).congr_deriv ?_
  subst hs
  generalize P.pow (c * P.pow (d + e * t) n) s = S
  generalize P.pow (d + e * t) (n * s) = R at *
  generalize P.pow (d + e * t) n = V at *
  field_simp
  ring

end

/-- RUBI 2.3 #73 -/
theorem rule88_offCut (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (O : OffCuts I P rule88.body F'
      [.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule88.conditions F' rule88.result rule88.integrals := by
  refine antiderivRecHoldsF_at (by decide) fun env hcs t hF => ?_
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule88, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "n" = n at *
  obtain ⟨⟨hL, k, hk⟩, hc, he, hn⟩ := hcs
  replace hk := (I.toInt?_eq _ _).1 hk
  have hs := sq_split K C B he hn (hF.mono fun v h => ⟨h.1.1.1, h.2, h.1.2⟩)
  have hu : ∀ v, P.powDefined (d + e * v) n → P.powDefined (d + e * v) (2 * a * b * f * n * I.ln F) ∧
      P.pow (c * P.pow (d + e * v) n) (2 * a * b * f * I.ln F) =
        P.pow c (2 * a * b * f * I.ln F) * P.pow (d + e * v) (2 * a * b * f * n * I.ln F) := fun v h => by
    have h1 := A.mul_int _ _ k h
    rw [show 2 * a * b * f * n * I.ln F = n * k by linear_combination n * hk, hk, K.pow_int, K.pow_int,
      h1.2, mul_zpow]
    exact ⟨h1.1, rfl⟩
  have hck : P.powDefined c (2 * a * b * f * I.ln F) := hk ▸ K.int_defined _ _ hc
  refine ⟨fun _ => P.pow c (2 * a * b * f * I.ln F), hasDerivAt_const _ _, ?_, ?_⟩
  · rw [hs.self_of_nhds.2.2, (hu t hF.self_of_nhds.1.1.1).2]
    ring
  · filter_upwards [hF, hs] with v h1 h2
    simp [hu v h1.1.1.1, h1.1.1.1, h1.1.1.2, h2.1, hck, hL]

/-- RUBI 2.3 #75 -/
theorem rule90_offCut (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (hS : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p)
    (hI : ∀ u, I.lt 0 u → I.lt 0 u⁻¹)
    (O : OffCuts I P rule90.body F'
      [.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule90.conditions F' rule90.result rule90.integrals := by
  refine antiderivRecHoldsF_at (by decide) fun env hcs t hF => ?_
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule90, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  obtain ⟨heg, ⟨hL, k, hk⟩, hm, hhm, hc, he, hn⟩ := hcs
  replace hk := (I.toInt?_eq _ _).1 hk
  have hh := K.ne_zero _ _ hhm
  have hs := sq_split K C B he hn (hF.mono fun v h => ⟨h.1.2.1.1, h.2, h.1.2.2⟩)
  have hG : ∀ v, g + h * v = h * e⁻¹ * (d + e * v) := fun v => by
    field_simp
    linear_combination heg
  have hck : P.powDefined c (2 * a * b * f * I.ln F) := hk ▸ K.int_defined _ _ hc
  have hem : P.powDefined e m := by
    rcases hm with ⟨j, hj⟩ | ⟨-, hr⟩
    · exact (I.toInt?_eq _ _).1 hj ▸ K.int_defined _ _ he
    · have := hS _ h m (hI _ hr) hhm
      rwa [show (h * e⁻¹)⁻¹ * h = e by field_simp] at this
  have hem0 := A.ne_zero _ _ hem
  have key : ∀ v, P.powDefined (g + h * v) m → P.powDefined (d + e * v) m ∧
      P.pow (g + h * v) m = P.pow h m * (P.pow e m)⁻¹ * P.pow (d + e * v) m := fun v hv => by
    have hv0 := K.ne_zero _ _ hv
    rcases hm with ⟨j, hj⟩ | ⟨-, hr⟩
    · have hj := (I.toInt?_eq _ _).1 hj
      subst hj
      have hu : d + e * v ≠ 0 := right_ne_zero_of_mul (hG v ▸ hv0)
      refine ⟨K.int_defined _ _ hu, ?_⟩
      rw [hG, K.pow_int, K.pow_int, K.pow_int, K.pow_int, mul_zpow, mul_zpow, inv_zpow]
    · have hr0 : h * e⁻¹ ≠ 0 := mul_ne_zero hh (inv_ne_zero he)
      have h1 := hS _ _ m (hI _ hr) hv
      rw [hG, inv_mul_cancel_left₀ hr0] at h1
      have h2 := (A.mul_base _ _ m (.inr hr) (hG v ▸ hv) h1).2
      have h3 := (A.mul_base (h * e⁻¹) e m (.inr hr) (by rwa [inv_mul_cancel_right₀ he]) hem).2
      rw [inv_mul_cancel_right₀ he] at h3
      refine ⟨h1, ?_⟩
      rw [hG, h2, h3, mul_inv_cancel_right₀ hem0]
  have hu : ∀ v, P.powDefined (d + e * v) m → P.powDefined (d + e * v) n →
      P.powDefined (d + e * v) (m + 2 * a * b * f * n * I.ln F) ∧
      P.pow (c * P.pow (d + e * v) n) (2 * a * b * f * I.ln F) * P.pow (d + e * v) m =
        P.pow c (2 * a * b * f * I.ln F) *
          P.pow (d + e * v) (m + 2 * a * b * f * n * I.ln F) := fun v h1 h2 => by
    have h3 := A.combo K 1 k 0 (m + 2 * a * b * f * n * I.ln F) h1 h2
      (by push_cast; linear_combination n * hk)
    refine ⟨h3.1, ?_⟩
    rw [h3.2, hk, K.pow_int, K.pow_int, mul_zpow, zpow_one, zpow_zero]
    ring
  refine ⟨fun _ => P.pow h m * P.pow c (2 * a * b * f * I.ln F) * (P.pow e m)⁻¹,
    hasDerivAt_const _ _, ?_, ?_⟩
  · have h0 := hF.self_of_nhds.1
    have h1 := key t h0.1
    rw [hs.self_of_nhds.2.2, h1.2]
    linear_combination P.pow h m * (P.pow e m)⁻¹ *
      P.pow F (a ^ 2 * f + b ^ 2 * f * I.ln (c * P.pow (d + e * t) n) ^ 2) * (hu t h1.1 h0.2.1.1).2
  · filter_upwards [hF, hs] with v h1 h2
    simp [(hu v (key v h1.1.1).1 h1.1.2.1.1).1, h1.1.2.1.1, h1.1.2.1.2, h2.1, hck, hL, hhm, hem, hem0]

/-- RUBI 2.3 #74, where the power of `d + e x` in the result has a value. -/
theorem rule89_offCut (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    {cs : List Cond} (hsub : rule89.conditions ⊆ cs)
    (O : OffCuts I P rule89.body F' [.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))])
    (hU : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ v, DefinedF I P (Function.update env "x" v) F' →
      P.powDefined (env "d" + env "e" * v)
        (2 * env "a" * env "b" * env "f" * env "n" * I.ln (env "F"))) :
    AntiderivRecHoldsF I P "x" cs F' rule89.result rule89.integrals := by
  refine antiderivRecHoldsF_at (by decide) fun env hcs t hF => ?_
  replace hU := hF.mono (hU env hcs)
  replace hcs := fun c hc => hcs c (hsub hc)
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule89, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "n" = n at *
  obtain ⟨hc, he, hn, hL⟩ := hcs
  have hs := sq_split K C B he hn (hF.mono fun v h => ⟨h.1.1.1, h.2, h.1.2⟩)
  have h0 := hF.self_of_nhds
  have hR := hU.self_of_nhds
  refine ⟨_, deriv_weight K A C (s := 2 * a * b * f * I.ln F) h0.1.1.1 h0.2 hR (by ring), ?_, ?_⟩
  · have := A.ne_zero _ _ hR
    rw [hs.self_of_nhds.2.2]
    generalize P.pow (d + e * t) (2 * a * b * f * n * I.ln F) = R at *
    field_simp
  · filter_upwards [hF, hs, hU] with v h1 h2 h3
    have h4 := A.ne_zero _ _ h3
    simp [h3, h4, h2.1, h2.2.1, h1.1.1.1, h1.1.1.2, hL]

/-- RUBI 2.3 #76, where the power of `d + e x` in the result has a value. -/
theorem rule91_offCut (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    {cs : List Cond} (hsub : rule91.conditions ⊆ cs)
    (O : OffCuts I P rule91.body F' [.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))])
    (hU : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ v, DefinedF I P (Function.update env "x" v) F' →
      P.powDefined (env "d" + env "e" * v)
        (env "m" + 2 * env "a" * env "b" * env "f" * env "n" * I.ln (env "F"))) :
    AntiderivRecHoldsF I P "x" cs F' rule91.result rule91.integrals := by
  refine antiderivRecHoldsF_at (by decide) fun env hcs t hF => ?_
  replace hU := hF.mono (hU env hcs)
  replace hcs := fun c hc => hcs c (hsub hc)
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule91, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  obtain ⟨heg, hc, he, hh, hn, hL⟩ := hcs
  have hs := sq_split K C B he hn (hF.mono fun v h => ⟨h.1.2.1.1, h.2, h.1.2.2⟩)
  have h0 := hF.self_of_nhds
  have hR := hU.self_of_nhds
  have hR0 := A.ne_zero _ _ hR
  have hu := K.ne_zero _ _ hR
  have hG : g + h * t = h * e⁻¹ * (d + e * t) := by
    field_simp
    linear_combination heg
  have hz := h0.2.ne_zero C
  refine ⟨_, (((deriv_monomial K h0.1.1).fun_mul (deriv_pow_comp K ((deriv_monomial K
    h0.1.2.1.1).const_mul c) (h0.2.1.2 (2 * a * b * f * I.ln F)).1)).fun_mul
      ((deriv_monomial K hR).fun_inv hR0)).congr_deriv ?_, ?_, ?_⟩
  · have h5 := right_ne_zero_of_mul hz
    generalize P.pow (g + h * t) m = Y
    generalize P.pow (c * P.pow (d + e * t) n) _ = S
    generalize P.pow (d + e * t) (m + 2 * a * b * f * n * I.ln F) = R at *
    generalize P.pow (d + e * t) n = V at *
    rw [hG]
    generalize d + e * t = u at *
    field_simp
    ring
  · rw [hs.self_of_nhds.2.2]
    generalize P.pow (d + e * t) (m + 2 * a * b * f * n * I.ln F) = R at *
    field_simp
  · filter_upwards [hF, hs, hU] with v h1 h2 h3
    have h4 := A.ne_zero _ _ h3
    simp [h3, h4, h2.1, h2.2.1, h1.1.1, h1.1.2.1.1, h1.1.2.1.2, hL]

/-- RUBI 2.3 #52 -/
theorem rule59_offCut (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (O : OffCuts I P rule59.body F'
      [.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]) :
    AntiderivRecHoldsF I P "x" rule59.conditions F' rule59.result rule59.integrals := by
  refine antiderivRecHoldsF_at (by decide) fun env hcs t hF => ?_
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule59, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "p" = p at *
  obtain ⟨-, ha, hb, he, hd⟩ := hcs
  have h0 := hF.self_of_nhds
  have hZ := h0.2.ne_zero C
  have hZp := (h0.2.1.2 p).1
  have hZ0 := A.ne_zero _ _ hZp
  have hV := B.deriv_pow C (F := F) (((hasStrictDerivAt_affine c d t).const_mul e).hasDerivAt)
    (hF.mono fun _ h => h.1.2.1)
  have hz : a + b * P.pow F (e * (c + d * t)) = a * (1 + b * a⁻¹ * P.pow F (e * (c + d * t))) := by
    field_simp
  refine ⟨_, ((deriv_pow_comp K ((hV.const_mul b).const_add a) h0.1.2.2).fun_mul
    ((deriv_pow_comp K ((hV.const_mul (b * a⁻¹)).const_add 1) hZp).fun_inv hZ0)).congr_deriv ?_, ?_, ?_⟩
  · generalize P.pow (a + b * P.pow F (e * (c + d * t))) p = X
    generalize P.pow (1 + b * a⁻¹ * P.pow F (e * (c + d * t))) p = Y at *
    rw [hz]
    generalize 1 + b * a⁻¹ * P.pow F (e * (c + d * t)) = Z at *
    field_simp
    ring
  · generalize P.pow (1 + b * a⁻¹ * P.pow F (e * (c + d * t))) p = Y at *
    field_simp
  · filter_upwards [hF] with v h1
    have h3 := (h1.2.1.2 p).1
    have h4 := A.ne_zero _ _ h3
    simp [h1.1.1, h1.1.2.1, h1.1.2.2, h3, h4, ha]

/-- Where `u^n` and `ln (c u^n)` have a value over ℝ, `u` is positive unless `n` is an integer, and then
the signs of `c` and `u` are related. -/
theorem pos_or_of_mul_pow_pos {E : Ext ℝ} {u n c : ℝ} {S : Prop}
    (h1 : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, n = k) (h2 : 0 < c * u ^ n)
    (h3 : ((∀ k : ℤ, ¬(Interp.real.withExt E).toInt? n = some k) ∨ S) ∨ (Interp.real.withExt E).lt 0 c)
    (h4 : S ∨
      ∀ k : ℤ, ¬(Interp.real.withExt E).toInt? (n * 2⁻¹) = some k) : 0 < u ∨ S := by
  rcases h1 with h1 | ⟨h0, k, hk⟩
  · exact .inl h1
  have hk' := ((Interp.real.withExt E).toInt?_eq _ _).2 hk
  rcases h3 with (h3 | h3) | (h3 : 0 < c)
  · exact absurd hk' (h3 k)
  · exact .inr h3
  rcases h4 with h4 | h4
  · exact .inr h4
  refine .inl (lt_of_not_ge fun h => ?_)
  rw [hk, Real.rpow_intCast] at h2
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | hk1
  · exact h4 j (((Interp.real.withExt E).toInt?_eq _ _).2 (by rw [hk]; push_cast; ring))
  · exact absurd (pos_of_mul_pos_right h2 h3.le) (hk1.zpow_neg (lt_of_le_of_ne h h0)).not_gt

/-- `1 + k F^q(x)` is not constant if `k ≠ 0`, `F ≠ 1`, and the derivative of `q` is not 0. -/
theorem varies_one_add_exp (E : Ext ℂ) {F k q' t : ℂ} {q : ℂ → ℂ} (hk : k ≠ 0) (hF1 : F ≠ 1)
    (hq : ∀ v, HasDerivAt q q' v) (h0 : q' ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined F (q v)) :
    Varies t fun v => 1 + k * (PowerExt.complexWith E).pow F (q v) := by
  have hX : HasExp (Interp.complex.withExt E) _ F := (ExpBase.complex E).of_deriv (hq t) h0 h
  exact ⟨_, .of_forall fun v => ⟨((hX.deriv (FunCalc.complexWith E) (hq v)).const_mul k).const_add 1,
    mul_ne_zero hk (mul_ne_zero (hX.ne_zero (FunCalc.complexWith E) _)
      (mul_ne_zero ((ExpBase.complex E).ln_ne _ hX.1 hF1) h0))⟩⟩

/-! ## Over ℝ and ℂ -/

theorem rule88_v2fractional_real : rule88.HoldsFX rule88.heads .real :=
  ⟨by simp [Supported, rule88.heads], fun E _ => rule88_offCut (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E) (ExpBase.real E)
    (.real E fun _ h _ he => List.mem_singleton.1 he ▸ by
      simp [rule88, DefinedF] at h
      exact h.1.1.2)⟩

theorem rule88_v2fractional_complex : rule88.HoldsFX rule88.heads .complex :=
  ⟨by simp [Supported, rule88.heads], fun E _ => ⟨cutThin_of_moves (by decide),
    rule88_offCut (PowerCalc.complexWith E) (PowerAlg.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E)
    (.complex E _ _)⟩⟩

theorem rule90_v2fractional_real : rule90.HoldsFX rule90.heads .real :=
  ⟨by simp [Supported, rule90.heads], fun E _ => rule90_offCut (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E) (ExpBase.real E) pos_mul_real inv_pos_real
    (.real E fun _ h _ he => List.mem_singleton.1 he ▸ by
      simp [rule90, DefinedF] at h
      exact h.2.1.1.2)⟩

theorem rule90_v2fractional_complex : rule90.HoldsFX rule90.heads .complex :=
  ⟨by simp [Supported, rule90.heads], fun E _ => ⟨cutThin_of_moves (by decide),
    rule90_offCut (PowerCalc.complexWith E) (PowerAlg.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E) pos_mul_complex inv_pos_complex
    (.complex E _ _)⟩⟩

theorem rule89_nondegenerate_v2fractional_real : rule89_nondegenerate.HoldsFX rule89_nondegenerate.heads .real :=
  ⟨by simp [Supported, rule89_nondegenerate.heads], fun E _ => rule89_offCut (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E) (ExpBase.real E) (by simp [rule89, rule89_nondegenerate])
    (.real E fun _ h _ he => List.mem_singleton.1 he ▸ by
      simp [rule89, DefinedF] at h
      exact h.1.1.2)
    fun env hcs v h => by
      have K := PowerCalc.realWith E
      simp [rule89_nondegenerate, CondF, evalF, DefinedF, K.pow_neg_one] at hcs
      simp [rule89_nondegenerate, rule89, DefinedF, evalF] at h
      refine (pos_or_of_mul_pow_pos h.1.1 h.1.2 hcs.2.2.2.2.1 hcs.2.2.2.2.2).elim .inl
        fun ⟨_, k, hk⟩ => ?_
      rw [((Interp.real.withExt E).toInt?_eq _ _).1 hk]
      exact K.int_defined _ _ (K.ne_zero _ _ h.1.1)⟩

theorem rule89_v2fractional_complex : rule89.HoldsFX rule89.heads .complex :=
  ⟨by simp [Supported, rule89.heads], fun E _ => ⟨cutThin_of_moves (by decide), by
    have O := OffCuts.complex E rule89.body rule89.offCutComplex
    refine rule89_offCut (PowerCalc.complexWith E) (PowerAlg.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E) (List.Subset.refl _)
      ⟨O.val, fun env h => ⟨(O.dom env h).1, fun e he => (O.dom env h).2 e (by simp_all [rule89])⟩⟩
      fun env _ v h => ?_
    have := (O.dom _ h).2 (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (by simp [rule89])
    simpa [evalF] using (this.1.2 _).1⟩⟩

theorem rule91_nondegenerate_v2fractional_real : rule91_nondegenerate.HoldsFX rule91_nondegenerate.heads .real :=
  ⟨by simp [Supported, rule91_nondegenerate.heads], fun E _ => rule91_offCut (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E) (ExpBase.real E) (by simp [rule91, rule91_nondegenerate])
    (.real E fun _ h _ he => List.mem_singleton.1 he ▸ by
      simp [rule91, DefinedF] at h
      exact h.2.1.1.2)
    fun env hcs v h => by
      have K := PowerCalc.realWith E
      simp [rule91_nondegenerate, CondF, evalF, DefinedF, K.pow_neg_one] at hcs
      simp [rule91_nondegenerate, rule91, DefinedF, evalF] at h
      obtain ⟨h0, -, he, hh, -, -, h1, h2, h3⟩ := hcs
      have fin : ∀ n : ℤ, (Interp.real.withExt E).toInt? (env "m" + 2 * env "a" * env "b" * env "f" *
          env "n" * (Interp.real.withExt E).ln (env "F")) = some n → _ := fun k hk =>
        ((Interp.real.withExt E).toInt?_eq _ _).1 hk ▸ K.int_defined _ k (K.ne_zero _ _ h.2.1.1)
      rcases h1 with (⟨k, hk⟩ | ⟨-, h1⟩) | ⟨-, k, hk⟩
      · have h4 : ¬ ∀ x : ℤ, ¬(Interp.real.withExt E).toInt? (env "m") = some x := fun h => h k hk
        simp only [h4, false_or] at h2 h3
        exact (pos_or_of_mul_pow_pos h.2.1.1 h.2.1.2 h2 h3).elim .inl fun ⟨_, k, hk⟩ => fin k hk
      · by_cases h4 : ∃ k : ℤ, env "m" = k
        · have h4 : ¬ ∀ x : ℤ, ¬(Interp.real.withExt E).toInt? (env "m") = some x := fun h =>
            h _ (((Interp.real.withExt E).toInt?_eq _ _).2 h4.choose_spec)
          simp only [h4, false_or] at h2 h3
          exact (pos_or_of_mul_pow_pos h.2.1.1 h.2.1.2 h2 h3).elim .inl fun ⟨_, k, hk⟩ => fin k hk
        · have h5 : 0 < env "g" + env "h" * v := h.1.resolve_right fun h => h4 h.2
          have h6 : env "g" + env "h" * v = env "h" * (env "e")⁻¹ * (env "d" + env "e" * v) := by
            field_simp
            linear_combination h0
          exact .inl (pos_of_mul_pos_right (h6 ▸ h5) (le_of_lt h1))
      · exact fin k hk⟩

theorem rule91_v2fractional_complex : rule91.HoldsFX rule91.heads .complex :=
  ⟨by simp [Supported, rule91.heads], fun E _ => ⟨cutThin_of_moves (by decide), by
    have O := OffCuts.complex E rule91.body rule91.offCutComplex
    refine rule91_offCut (PowerCalc.complexWith E) (PowerAlg.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E) (List.Subset.refl _)
      ⟨O.val, fun env h => ⟨(O.dom env h).1, fun e he => (O.dom env h).2 e (by simp_all [rule91])⟩⟩
      fun env _ v h => ?_
    have := (O.dom _ h).2 (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (by simp [rule91])
    simpa [evalF] using (this.1.2 _).1⟩⟩

theorem rule59_v2fractional_complex : rule59.HoldsFX rule59.heads .complex :=
  ⟨by simp [Supported, rule59.heads], fun E _ => ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [rule59, CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_neg_one, -eventually_and] at hcs hF ⊢
      obtain ⟨-, ha, hb, he, hd, hF1⟩ := hcs
      exact ⟨hF.mono fun v h => ⟨.inl ha, h.2.1⟩, varies_one_add_exp E (mul_ne_zero hb (inv_ne_zero ha)) hF1
        (fun v => ((hasStrictDerivAt_affine _ _ v).const_mul _).hasDerivAt) (mul_ne_zero he hd)
        (hF.mono fun v h => h.2.1)⟩,
    rule59_offCut (PowerCalc.complexWith E) (PowerAlg.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E)
    (.complex E _ _)⟩⟩

/-! ## A power of a power -/

/-- RUBI 2.3 #107, where the power of `d + e x` in the result has a value. -/
theorem listRule107_offCut (K : PowerCalc I P) (A : PowerAlg I P) {cs : List Cond}
    (O : OffCuts I P listRule107.body F' [])
    (hU : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ v, DefinedF I P (Function.update env "x" v) F' →
      P.powDefined (env "d" + env "e" * v) (env "k" * env "m")) :
    AntiderivRecHoldsF I P "x" cs F' listRule107.result listRule107.integrals := by
  refine antiderivRecHoldsF_at (by decide) fun env hcs t hF => ?_
  replace hU := hF.mono (hU env hcs)
  rw [O.val]
  replace hF := O.eventually hF
  simp [listRule107, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
  have h0 := hF.self_of_nhds
  have hR := hU.self_of_nhds
  refine ⟨_, deriv_pow_pow K A h0.1.2.1 h0.1.2.2 hR, ?_, ?_⟩
  · have := A.ne_zero _ _ hR
    generalize P.pow (env "d" + env "e" * t) (env "k" * env "m") = R at *
    field_simp
  · filter_upwards [hF, hU] with v h h1
    have h2 := A.ne_zero _ _ h1
    simp [h, h1, h2]

theorem listRule107_nondegenerate_v2fractional_real :
    listRule107_nondegenerate.HoldsFX listRule107_nondegenerate.heads .real :=
  ⟨by simp [Supported, listRule107_nondegenerate.heads, Heads.polyQ], fun E _ =>
    listRule107_offCut (PowerCalc.realWith E) (PowerAlg.realWith E) (.real E (by simp)) fun env hcs v h => by
      have K := PowerCalc.realWith E
      simp [listRule107_nondegenerate, CondF, evalF, DefinedF, K.pow_neg_one] at hcs
      simp [listRule107_nondegenerate, listRule107, DefinedF, evalF] at h
      exact pow_mul_defined_real h.1.2.1 h.1.2.2 hcs.2.2.2.2⟩

theorem listRule107_v2fractional_complex : listRule107.HoldsFX listRule107.heads .complex :=
  ⟨by simp [Supported, listRule107.heads, Heads.polyQ], fun E _ => ⟨cutThin_of_moves (by decide), by
    have O := OffCuts.complex E listRule107.body listRule107.offCutComplex
    refine listRule107_offCut (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      ⟨O.val, fun env h => ⟨(O.dom env h).1, by simp⟩⟩ fun env _ v h => ?_
    have := (O.dom _ h).2 (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (by simp [listRule107])
    simpa [evalF] using (this.1.2 _).1⟩⟩

end OSR.Rubi.S2_3
