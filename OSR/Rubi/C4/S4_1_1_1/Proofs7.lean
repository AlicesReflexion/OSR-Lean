module

public import OSR.Rubi.C4.S4_1_1_1.Stated6
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b sin u)^n dx` for `a² = b²` and `a > 0`: with `z = (1 - b sin u/a)/2`,
`1 - z = (a + b sin u)/(2 a)` and `cos² u = 4 z (1 - z)`.

`∫ (b sin u)^n dx` over ℝ, away from `cos u = 0`: with `z = sin² u`, `√(1 - z) = √(cos² u)` is
`± cos u`.  Over ℂ `cos² u` can be on the cut of the root. -/

namespace OSR.Rubi.S4_1_1_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule12_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off)
    (C : FunCalc I) (R : EllipticRoot I P)
    (rd : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (off : ∀ u, I.cos u ≠ 0 → Off (I.sin u ^ 2)) (sqr : ∀ u : 𝕜, I.rootDefined (u ^ 2) 2) :
    ExcludedIsolatedF I P "x" rule12.conditions rule12.body rule12.excluded ∧
    AntiderivHoldsUnderF I P "x" rule12.conditions (away rule12.body rule12.excluded)
      rule12.result := by
  have cd : ∀ c d t : 𝕜, HasDerivAt (fun v => I.cos (c + d * v)) (-I.sin (c + d * t) * d) t :=
    fun c d t => (C.cos _).comp t (by simpa using ((hasDerivAt_id' t).const_mul d).const_add c)
  refine ⟨fun env hcs t _ e he => ?_, ?_⟩
  · simp [rule12, CondF, DefinedF, evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and, Function.update_self,
      Function.update_of_ne (show "c" ≠ "x" by decide),
      Function.update_of_ne (show "d" ≠ "x" by decide)]
    have h := cd (env "c") (env "d") t
    by_cases h0 : I.cos (env "c" + env "d" * t) = 0
    · refine h.eventually_ne (mul_ne_zero (neg_ne_zero.2 fun hs => ?_) hcs.2.2.1)
      have := C.sq (env "c" + env "d" * t)
      rw [h0, hs] at this
      simp at this
    · exact nhdsWithin_le_nhds (h.continuousAt.eventually_ne h0)
  intro env hcs t hF
  simp [rule12, away, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hn, hb, hd, -⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ¬NonposInt ((n + 1) * 2⁻¹) := not_nonposInt.2 fun m h => hn (-(4 * m) - 2) (by
    push_cast; field_simp at h; linear_combination 2 * h)
  have hn1 : n + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have c0 := hF2.self_of_nhds
  have s0 : I.sin (c + d * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ p1)
  have rn : ∀ u, I.cos u ≠ 0 → I.root (I.cos u ^ 2) 2 ≠ 0 := fun u hu =>
    R.root_ne (sqr _) (pow_ne_zero 2 hu)
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, .of_forall fun v => sqr _,
    hF2.mono fun v hv => .inl ⟨⟨⟨hb, hd⟩, hn1⟩, rn _ hv⟩⟩,
    hF2.mono fun v hv => .inl ⟨by ring, hB, .inl (off _ hv)⟩⟩, ?_⟩
  have ds : HasDerivAt (fun v => I.sin (c + d * v)) (I.cos (c + d * t) * d) t :=
    (C.sin _).comp t (by simpa using ((hasDerivAt_id' t).const_mul d).const_add c)
  have dc := cd c d t
  have r0 := rn _ c0
  have r2 := R.sq _ (sqr (I.cos (c + d * t)))
  have dr := (rd _ (sqr _) (pow_ne_zero 2 c0)).comp t (dc.fun_pow 2)
  have d1 := K.hasDerivAt_comp' (f := fun v => b * I.sin (c + d * v)) (p := n + 1)
    (K.defined_add_one p1) (ds.const_mul b)
  have e1 : 1 - I.sin (c + d * t) ^ 2 = I.cos (c + d * t) ^ 2 := by
    linear_combination -(C.sq (c + d * t))
  have e2 : P.pow (I.cos (c + d * t) ^ 2) (-2⁻¹) * I.root (I.cos (c + d * t) ^ 2) 2 = 1 := by
    have wr := sqr (I.cos (c + d * t))
    have w0 := pow_ne_zero 2 c0
    have h1 := (A.mul_int _ 4⁻¹ 2 (R.defined _ _ wr w0)).2
    have h4 : (4 : 𝕜)⁻¹ * ((2 : ℤ) : 𝕜) = 2⁻¹ := by norm_num
    rw [h4] at h1
    have h3 : I.root (I.cos (c + d * t) ^ 2) 2 = P.pow (I.cos (c + d * t) ^ 2) 2⁻¹ := by
      rw [R.root_sq _ wr w0, h1]
      norm_cast
    rw [h3, ← (A.add _ _ _ (R.defined _ _ wr w0) (R.defined _ _ wr w0)).2, neg_add_cancel]
    simpa using K.pow_int (I.cos (c + d * t) ^ 2) 0
  simp only [Function.comp_def] at dr
  have h := (H.mul_left (a := 2⁻¹) (b := (n + 1) * 2⁻¹) (c := (n + 3) * 2⁻¹) (p := -2⁻¹)
    (ρ := 2 * d * I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)
    (y := fun v => P.pow (b * I.sin (c + d * v)) (n + 1) *
      (I.cos (c + d * v) * (I.root (I.cos (c + d * v) ^ 2) 2)⁻¹))
    (z := fun v => I.sin (c + d * v) ^ 2) hB (by ring) rfl (off _ c0)
    ((d1.fun_mul (dc.fun_mul (dr.fun_inv r0))).congr_deriv (by
      push_cast
      field_simp
      generalize I.root (I.cos (c + d * t) ^ 2) 2 = r at *
      linear_combination -(P.pow (b * I.sin (c + d * t)) (n + 1) * I.sin (c + d * t) ^ 2) * r2)) ((ds.fun_pow 2).congr_deriv (by push_cast; field_simp))).mul_const
        ((n + 1)⁻¹ * (d⁻¹ * b⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [e1, K.pow_add_one n (K.ne_zero _ _ p1)]
  generalize P.pow (I.cos (c + d * t) ^ 2) (-2⁻¹) = X at *
  generalize I.root (I.cos (c + d * t) ^ 2) 2 = r at *
  have hX : X = r⁻¹ := eq_inv_of_mul_eq_one_left e2
  rw [hX]
  field_simp
  rw [r2]
  ring

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule12_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule12.heads]) hE) (FunCalc.realWith E) (EllipticRoot.real E)
    (InvCalc.real.root)
    (fun u h => show Real.sin u ^ 2 < 1 by
      have h1 := Real.sin_sq_add_cos_sq u
      have h2 : 0 < Real.cos u ^ 2 := sq_pos_of_ne_zero h
      linarith)
    (fun u => ⟨Interp.real.toInt?_eq _ _ |>.2 (by norm_num), sq_nonneg u⟩)⟩

theorem rule21_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off)
    (R : EllipticRoot I P) (two : I.lt 0 2)
    (hroot : ∀ u p, P.powDefined u p → (∀ k : ℤ, p ≠ k) → I.rootDefined u 2)
    (rd : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (sin : ∀ u, HasDerivAt I.sin (I.cos u) u) (cos : ∀ u, HasDerivAt I.cos (-I.sin u) u)
    (sc : ∀ u, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" rule21.conditions rule21.body rule21.result := by
  intro env hcs t hF
  simp [rule21, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hab, hn, ha, hb, hd, hn0⟩ := hcs
  have ha0 := (H.inv_pos a ha).2
  have h20 := (H.inv_pos 2 two).2
  have hn' : ∀ k : ℤ, n ≠ k := fun k hk => hn (2 * k) (by rw [hk]; push_cast; ring)
  have hq : ∀ k : ℤ, n + -2⁻¹ ≠ k := fun k hk => hn (2 * k + 1) (by
    push_cast; field_simp at hk; linear_combination hk)
  -- the powers of `w = a + b sin u`
  have pw : ∀ w, P.powDefined w n → w ≠ 0 ∧ I.rootDefined w 2 ∧ P.powDefined (2⁻¹ * (a⁻¹ * w)) (n + -2⁻¹) ∧
      P.powDefined a (n + -2⁻¹) ∧ P.powDefined 2 (n + -2⁻¹) ∧
      P.pow w n = P.pow 2 (n + -2⁻¹) * P.pow a (n + -2⁻¹) * P.pow (2⁻¹ * (a⁻¹ * w)) (n + -2⁻¹) *
        I.root w 2 := fun w hw => by
    have w0 := K.ne_zero _ _ hw
    have wr := hroot w n hw hn'
    have d1 := R.defined w (n + -2⁻¹) wr w0
    obtain ⟨d2, d3, e1⟩ := H.split A ha d1
    obtain ⟨d4, d5, e2⟩ := H.split A two d2
    refine ⟨w0, wr, d4, d3, d5, ?_⟩
    have e3 : I.root w 2 = P.pow w 2⁻¹ := by
      have := (A.mul_int w 4⁻¹ 2 (R.defined _ _ wr w0)).2
      have h4 : (4 : 𝕜)⁻¹ * ((2 : ℤ) : 𝕜) = 2⁻¹ := by norm_num
      rw [h4] at this
      rw [R.root_sq w wr w0, this]
      norm_cast
    have e4 := (A.add w (n + -2⁻¹) 2⁻¹ d1 (R.defined _ _ wr w0)).2
    rw [neg_add_cancel_right] at e4
    rw [e4, e1, e2, e3]
    ring
  have e2 : ∀ s, 1 - 2⁻¹ * (1 + -(b * s * a⁻¹)) = 2⁻¹ * (a⁻¹ * (a + b * s)) := fun s => by
    field_simp; ring
  have hsv : ∀ v, HasDerivAt (fun v => I.sin (c + d * v)) (I.cos (c + d * v) * d) v := fun v =>
    (sin _).comp v (by simpa using ((hasDerivAt_id' v).const_mul d).const_add c)
  have key : ∀ v, P.powDefined (a + b * I.sin (c + d * v)) n → _ := fun v hv =>
    H.comp_symm (a := 2⁻¹ + -n) (b := 2⁻¹) (c := 3 * 2⁻¹) (p := n + -2⁻¹) (t := v)
      (z := fun v => 2⁻¹ * (1 + -(b * I.sin (c + d * v) * a⁻¹)))
      (z' := 2⁻¹ * -(b * (I.cos (c + d * v) * d) * a⁻¹))
      (Hyp2F1Calc.half_not_nonposInt (by field_simp)) (by field_simp; norm_num) (by ring) hq
      (by rw [e2]; exact (pw _ hv).2.2.1)
      ((((hsv v).const_mul b).mul_const a⁻¹).fun_neg.const_add 1 |>.const_mul 2⁻¹)
  have p0 := hF.self_of_nhds
  obtain ⟨w0, wr, d1, d2, d3, e3⟩ := pw _ p0
  obtain ⟨h1, F', h2, h3⟩ := key t p0
  rw [e2] at h3
  have r0 := R.root_ne wr w0
  have r2 := R.sq _ wr
  have hr := (rd _ wr w0).comp t (((hsv t).const_mul b).const_add a)
  have hc : HasDerivAt (fun v => I.cos (c + d * v)) (-I.sin (c + d * t) * d) t :=
    (cos _).comp t (by simpa using ((hasDerivAt_id' t).const_mul d).const_add c)
  have hsc := sc (c + d * t)
  have e4 : n + 2⁻¹ = (n + -2⁻¹) + 1 := by field_simp; ring
  refine ⟨⟨⟨⟨e4 ▸ K.defined_add_one d3, d2⟩, hF.mono fun v hv => (pw _ hv).2.1,
    hF.mono fun v hv => Or.inl ⟨hd, R.root_ne (pw _ hv).2.1 (pw _ hv).1⟩⟩, Or.inl ha0,
    hF.mono fun v hv => (key v hv).1⟩,
    ((((hc.const_mul (P.pow 2 (n + 2⁻¹) * P.pow a (n + -2⁻¹) * b)).fun_mul
      ((hr.fun_inv r0).mul_const d⁻¹)).fun_mul h2).fun_neg).congr_deriv ?_⟩
  rw [e3, e4, K.pow_add_one _ h20]
  simp only [Function.comp] at *
  generalize F 2⁻¹ (2⁻¹ + -n) (3 * 2⁻¹) (2⁻¹ * (1 + -(b * I.sin (c + d * t) * a⁻¹))) = W at *
  generalize P.pow (2⁻¹ * (a⁻¹ * (a + b * I.sin (c + d * t)))) (n + -2⁻¹) = X at *
  generalize I.root (a + b * I.sin (c + d * t)) 2 = r at *
  generalize P.pow 2 (n + -2⁻¹) = p at *
  generalize P.pow a (n + -2⁻¹) = q at *
  generalize I.sin (c + d * t) = s, I.cos (c + d * t) = u at *
  -- `X` from the equation, and `cos²` in terms of `z` and `r²`
  have hX : X = (1 + -(b * s * a⁻¹)) * F' + W := by
    have : (2 : 𝕜) * 2⁻¹ = 1 := by field_simp
    linear_combination (-2 : 𝕜) * h3 + (X - W - (1 + -(b * s * a⁻¹)) * F') * this
  have hu : a ^ 2 * u ^ 2 = (a - b * s) * r ^ 2 := by
    rw [r2]; linear_combination a ^ 2 * hsc - s ^ 2 * hab
  have hu' : u ^ 2 = (a - b * s) * r ^ 2 * (a ^ 2)⁻¹ := by field_simp; linear_combination hu
  have hb2 : b ^ 2 = a ^ 2 := by linear_combination -hab
  rw [hX]
  field_simp
  linear_combination p * q * (W * a + r ^ 2 * F') * (hu + u ^ 2 * hb2) - p * q * W * a * r ^ 2 * r2

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule21_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule21.heads]) hE) (EllipticRoot.real E) two_pos
    (fun u p hu hp => ⟨Interp.real.toInt?_eq _ _ |>.2 (by norm_num), (hu.resolve_right fun h => h.2.elim hp).le⟩)
    (InvCalc.real.root) Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule21_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule21.heads]) hE) (EllipticRoot.complex E) ⟨rfl, rfl, by simp⟩
    (fun u p hu hp => ⟨Interp.complex.toInt?_eq _ _ |>.2 (by norm_num), Or.inl (hu.resolve_right fun h => h.2.elim hp)⟩)
    (InvCalc.complex.root) Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq⟩

end

end OSR.Rubi.S4_1_1_1
