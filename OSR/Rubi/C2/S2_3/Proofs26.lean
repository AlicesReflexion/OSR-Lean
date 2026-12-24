module

public import OSR.Rubi.C2.S2_3.Proofs24
public import OSR.Rubi.C2.S2_3.Stated13
public import OSR.Toolkit.BranchCutSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 2.3 #95, with a locally constant factor, over ℂ -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `y ^ p` for `y = e ^ L` moves with `L`, off the cut of the power. -/
theorem deriv_exp_pow (E : Ext ℂ) {F q' t p : ℂ} {q : ℂ → ℂ}
    (hX : HasExp (Interp.complex.withExt E) (PowerExt.complexWith E) F) (hq : HasDerivAt q q' t)
    (h : F ^ q t ∈ Complex.slitPlane) :
    HasDerivAt (fun v => (F ^ q v) ^ p) ((F ^ q t) ^ p * (p * (Complex.log F * q'))) t := by
  have h0 := Complex.slitPlane_ne_zero h
  have h1 : HasDerivAt (fun v => F ^ q v) (F ^ q t * (Complex.log F * q')) t :=
    hX.deriv (FunCalc.complexWith E) hq
  refine (h1.cpow_const h).congr_deriv ?_
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  field_simp

theorem hasDerivAt_affine' (c d v : ℂ) : HasDerivAt (fun v => c + d * v) d v :=
  (hasStrictDerivAt_affine c d v).hasDerivAt

/-- RUBI 2.3 #95 with a locally constant factor, off the cut of the power. -/
theorem rule55_corrected_holdsF (E : Ext ℂ) :
    AntiderivSubstHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule55_corrected.conditions
      (cutAway rule55_corrected.body rule55_corrected.offCutComplex) rule55_corrected.result
      rule55_corrected.integrals rule55_corrected.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  replace hF := hF.mono fun v hv => (definedF_cutAway_complex _ _).1 hv
  rw [evalF_cutAway]
  simp [rule55_corrected, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
    (PowerCalc.complexWith E).pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = F,
    env "e" = e, env "c" = c, env "d" = d, env "p" = p at *
  generalize (Interp.complex.withExt E).ext.fn "s" [g, h, G, d, e, F] = s at *
  obtain ⟨⟨hsd, hs⟩, hd, he, hg, hh, h1, -, m, hm⟩ := hcs
  have C := FunCalc.complexWith E
  have hf := hF.mono fun v h => h.1
  have hcut := hF.mono fun v h => h.2.2
  have hX : HasExp (Interp.complex.withExt E) (PowerExt.complexWith E) F :=
    (ExpBase.complex E).of_deriv ((hasStrictDerivAt_affine c d t).const_mul e).hasDerivAt
      (mul_ne_zero he hd) (hf.mono fun v h => h.2.1)
  have hG : HasExp (Interp.complex.withExt E) (PowerExt.complexWith E) G :=
    (ExpBase.complex E).of_deriv ((hasStrictDerivAt_affine f g t).const_mul h).hasDerivAt
      (mul_ne_zero hh hg) (hf.mono fun v h => h.1)
  have hL := (ExpBase.complex E).ln_ne _ hX.1 h1
  have hm' : s = m := ((Interp.complex.withExt E).toInt?_eq _ _).1 hm
  have h2 := fun v => exp_pow_complex E (Complex.log F * (e * (c + d * v) * s⁻¹)) hm'
  have h4 : ∀ v, Complex.log F * (e * (c + d * v) * s⁻¹) * s = Complex.log F * (e * (c + d * v)) := fun v => by
    field_simp
  have hys : ∀ v, (PowerExt.complexWith E).powDefined ((PowerExt.complexWith E).pow F (e * (c + d * v) * s⁻¹)) s ∧
      (PowerExt.complexWith E).pow ((PowerExt.complexWith E).pow F (e * (c + d * v) * s⁻¹)) s =
        (PowerExt.complexWith E).pow F (e * (c + d * v)) := fun v => by
    rw [(hX.2 _).2, (hX.2 (e * (c + d * v))).2]
    exact ⟨(h2 v).1, (h2 v).2.trans (congrArg _ (h4 v))⟩
  have hq := ((hasStrictDerivAt_affine c d t).const_mul e).mul_const s⁻¹
  have hY := deriv_exp_pow E (p := -(s * (g * h * (Interp.complex.withExt E).ln G *
    (d * e * (Interp.complex.withExt E).ln F)⁻¹))) hX hq.hasDerivAt hcut.self_of_nhds
  have hGd := hG.deriv C ((hasDerivAt_affine' f g t).const_mul h)
  refine ⟨fun v => s * ((PowerExt.complexWith E).pow G (h * (f + g * v)) * (PowerExt.complexWith E).pow
    ((PowerExt.complexWith E).pow F (e * (c + d * v) * s⁻¹)) (-(s * (g * h * (Interp.complex.withExt E).ln G *
      (d * e * (Interp.complex.withExt E).ln F)⁻¹)))) * (d * e * (Interp.complex.withExt E).ln F)⁻¹,
    _, _, hX.strict C hq, ?_, (((hGd.mul hY).const_mul s).mul_const
    (d * e * (Interp.complex.withExt E).ln F)⁻¹).congr_deriv ?_, ?_, ?_⟩
  · simp [hX.ne_zero C, hL, he, hd, hs]
  · change s * (_ * (Complex.log G * (h * g)) * _ + _ * (_ * (-(s * (g * h * Complex.log G * (d * e * Complex.log F)⁻¹)) *
      (Complex.log F * (e * d * s⁻¹))))) * _ = 0
    have hL' : Complex.log F ≠ 0 := hL
    field_simp
    ring
  · beta_reduce
    rw [(hys t).2]
    have h0 := Complex.slitPlane_ne_zero hcut.self_of_nhds
    generalize (PowerExt.complexWith E).pow (a + b * (PowerExt.complexWith E).pow F (e * (c + d * t))) p = w
    generalize s * (g * h * (Interp.complex.withExt E).ln G * (d * e * (Interp.complex.withExt E).ln F)⁻¹) = q
    generalize (PowerExt.complexWith E).pow F (e * (c + d * t) * s⁻¹) = y at *
    generalize (Interp.complex.withExt E).ln F = L at *
    generalize (PowerExt.complexWith E).pow G (h * (f + g * t)) = z
    change z * w = s * (z * y ^ (-q)) * (d * e * L)⁻¹ * (y ^ (q + -1) * w * (y * (L * (e * d * s⁻¹))))
    rw [Complex.cpow_neg, Complex.cpow_add _ _ h0, Complex.cpow_neg_one]
    have h3 : y ^ q ≠ 0 := by simp [Complex.cpow_eq_zero_iff, h0]
    field_simp
  · filter_upwards [hf, hcut] with v h h3
    simp only [(hys v).2]
    simp [-mul_inv_rev, h, hys v, hsd, hs, hd, he, hL, hX.1, hG.1, (hX.2 _).1,
      show ∀ p, (PowerExt.complexWith E).powDefined _ p from fun p => .inl h3]

/-- RUBI 2.3 #95 with a locally constant factor, over ℂ. -/
theorem rule55_corrected_v2fractional_complex :
    rule55_corrected.HoldsFX rule55_corrected.heads .complex := by
  refine ⟨by simp [Supported, rule55_corrected.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    clear he
    simp [rule55_corrected, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
      (PowerCalc.complexWith E).pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = F,
      env "e" = e, env "c" = c, env "d" = d, env "p" = p at *
    generalize (Interp.complex.withExt E).ext.fn "s" [g, h, G, d, e, F] = s at *
    obtain ⟨⟨hsd, hs⟩, hd, he, hg, hh, h1, -, m, hm⟩ := hcs
    have hq := fun v => ((hasDerivAt_affine' c d v).const_mul e).mul_const s⁻¹
    have hX : HasExp (Interp.complex.withExt E) (PowerExt.complexWith E) F :=
      (ExpBase.complex E).of_deriv ((hasStrictDerivAt_affine c d t).const_mul e).hasDerivAt
        (mul_ne_zero he hd) (hF.mono fun v h => h.2.1)
    have hL := (ExpBase.complex E).ln_ne _ hX.1 h1
    exact ⟨.of_forall fun v => ⟨⟨hsd, .inl hs⟩, (hX.2 _).1⟩, _, .of_forall fun v =>
      ⟨hX.deriv (FunCalc.complexWith E) (hq v), mul_ne_zero (hX.ne_zero (FunCalc.complexWith E) _)
        (mul_ne_zero hL (mul_ne_zero (mul_ne_zero he hd) (inv_ne_zero hs)))⟩⟩
  · exact rule55_corrected_holdsF E

end OSR.Rubi.S2_3
