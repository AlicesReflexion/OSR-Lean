module

public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Rubi.C8.S8_9.Lemmas
public import OSR.Rubi.C8.S8_9.Lemmas2
public import OSR.Rubi.C8.S8_9.Stated
public import OSR.Rubi.C8.S8_9.Stated3
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: proofs (core v2 layout, docs/core-v2.md)

The rules whose result is `ExpIntegralEi`, `Erf`, `Erfi`, `Γ(a, z)`, or `ln` of an expression in the
product logarithm.  `x^m` and the powers of `W(a x^n)` are written with `z = W(z) e^W(z)`. -/

namespace OSR.Rubi.S8_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {W Ei GE GEi : 𝕜 → 𝕜} {D DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

/-- RUBI 8.9 #14, in any interpretation with these laws. -/
theorem rule14_holdsF (K : PowerCalc I P) (C : FunCalc I) (wc : ProductLogCalc I W D) (ei :
    IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hDE : ∀ z : 𝕜, z ≠ 0 → z ∈ DE) :
    AntiderivHoldsUnderF I P "x" rule14.conditions rule14.body rule14.result := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, ei.head,
    ei.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb, hd⟩ := hcs
  obtain ⟨hD, hF1⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, W (a + b * x) ≠ 0 := hF1.mono fun x h h0 => by
    rcases h with h | h
    · exact h.1 h0
    · exact K.ne_zero _ _ h (by rw [h0, zero_mul])
  have h1 : ∀ᶠ x in 𝓝 t, W (a + b * x) ∈ DE :=
    hz.mono fun x h => hDE _ h
  have hw := hz.self_of_nhds
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  obtain ⟨g, hg, hg'⟩ := ei.deriv _ h1.self_of_nhds
  have H := hg.comp t ((wc.deriv _ hD.self_of_nhds hw).comp t (affine_deriv' (a := a) (b := b)))
  refine ⟨by from_hyps, (H.mul_const (d⁻¹ * b⁻¹)).congr_deriv ?_⟩
  have hX := C.exp_ne (W (a + b * t))
  have hg2 : g = I.exp (W (a + b * t)) * (W (a + b * t))⁻¹ := by rw [← hg']; field_simp
  have hz1 := wc.mul_exp _ hD.self_of_nhds
  have hz2 := wc.arg_ne _ hD.self_of_nhds hw
  rw [hg2, show d + d * W (a + b * t) = d * (1 + W (a + b * t)) by ring]
  field_simp
  linear_combination hz1

/-- RUBI 8.9 #14, over ℝ. -/
theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.productLog, Heads.expIntegralEi],
    fun E hE => rule14_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
      (ProductLogCalc.real (hE.single (by simp [rule14.heads]))) (S8_3.expIntegralEiCalc_real
          (hE.single (by simp [rule14.heads])))
      (fun _ h => h)⟩

/-- RUBI 8.9 #18 with the added condition, in any interpretation with these laws. -/
theorem rule18_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (wc :
    ProductLogCalc I W D) (gc : OSR.Rubi.S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : GammaPos I P Γ₂ DG)
    (hl : ∀ c w p : 𝕜, I.lt c 0 → (∀ k : ℤ, ¬p = k) → P.powDefined (c * w) p → I.lt 0 (-w)) :
    AntiderivHoldsUnderF I P "x" rule18_nondegenerate.conditions rule18_nondegenerate.body
        rule18_nondegenerate.result := by
  intro env hcs t hF
  simp [rule18_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head,
    wc.dom, gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a + b * x ∈ D := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a + b * x)) p := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, I.lt 0 (-W (a + b * x)) := hp.mono fun x h => hl _ _ _ ‹I.lt c 0› ‹∀ k : ℤ,
      ¬p = k› h
  have h2 : ∀ᶠ x in 𝓝 t, -W (a + b * x) ∈ DG (p + 1) := h1.mono fun x h => gp.mem _ _ h
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (-W (a + b * x)) p := h1.mono fun x h => gp.defined _ _ h
  have h4 : ∀ᶠ x in 𝓝 t, P.pow (-W (a + b * x)) p ≠ 0 := h3.mono fun x h => A.ne_zero _ _ h
  have h5 : ∀ᶠ x in 𝓝 t, P.pow (c * W (a + b * x)) p = P.pow (-W (a + b * x)) p * P.pow (-c) p :=
    (h1.and hp).mono fun x h => by
      have e : c * W (a + b * x) = -W (a + b * x) * -c := by ring
      rw [e, gp.mul _ _ _ h.1 (e ▸ h.2)]
  have h6 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬d = 0) ∧ ¬P.pow (-W (a + b * x)) p = 0 ∨
      P.powDefined (b * d * P.pow (-W (a + b * x)) p) (-1) := h4.mono fun x h => .inl ⟨⟨hb, hd⟩, h⟩
  refine ⟨by from_hyps, ?_⟩
  have hw : W (a + b * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hw
  have H := (gp.deriv (p + 1) _ h1.self_of_nhds).comp t
    ((wc.deriv _ hD.self_of_nhds hw).comp t (affine_deriv' (a := a) (b := b))).neg
  refine ((H.mul_const (P.pow (-c) p * (d⁻¹ * b⁻¹))).congr_of_eventuallyEq
    ((h4.and h5).mono fun x h => ?_)).congr_deriv ?_
  · have := h.1
    simp only [h.2, Function.comp, Pi.neg_apply]
    field_simp
  · have hX := C.exp_ne (W (a + b * t))
    have hz1 := wc.mul_exp _ hD.self_of_nhds
    rw [h5.self_of_nhds, neg_neg, add_neg_cancel_right,
      show d + d * W (a + b * t) = d * (1 + W (a + b * t)) by ring]
    field_simp
    linear_combination P.pow (-W (a + b * t)) p * P.pow (-c) p * hz1

/-- RUBI 8.9 #18 with the added condition, over ℝ. -/
theorem rule18_nondegenerate_v2fractional_real : CRule.HoldsFX rule18_nondegenerate.heads
    rule18_nondegenerate .real :=
  ⟨by simp [Supported, rule18_nondegenerate.heads, rule18.heads, Heads.productLog,
      Heads.incompleteGamma],
    fun E hE => rule18_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
        (FunCalc.realWith E)
      (ProductLogCalc.real (hE.single (by simp [rule18_nondegenerate.heads, rule18.heads])))
          (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule18_nondegenerate.heads,
          rule18.heads])))
      (GammaPos.real (hE.single (by simp [rule18_nondegenerate.heads, rule18.heads]))) fun c w p hc
          hp h =>
    neg_pos.2 (neg_of_mul_pos_right (h.resolve_right fun h => h.2.elim hp) hc.le)⟩

/-- RUBI 8.9 #23, in any interpretation with these laws. -/
theorem rule23_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (R : PowerInv I P) (wc
    : ProductLogCalc I W D) (ei : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hDE : ∀ z
    : 𝕜, z ≠ 0 → z ∈ DE) :
    AntiderivHoldsUnderF I P "x" rule23.conditions rule23.body rule23.result := by
  intro env hcs t hF
  simp [rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, ei.head,
    ei.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, p = k›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hk0 : (k : 𝕜) ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hw0 : ∀ x, P.powDefined x n → a * P.pow x n ∈ D → W (a * P.pow x n) ≠ 0 := fun x h h' =>
    wc.ne_zero _ h' (mul_ne_zero ha (A.ne_zero _ _ h))
  have h1 : ∀ᶠ x in 𝓝 t, -(k * W (a * P.pow x n)) ∈ DE :=
    (hn.and hD).mono fun x h => hDE _ (neg_ne_zero.2 (mul_ne_zero hk0 (hw0 x h.1 h.2)))
  have h2 : P.powDefined a k := K.int_defined _ _ ha
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  rw [‹n * k = -1›, K.pow_neg_one] at hT
  have hT0 := A.ne_zero _ _ hn.self_of_nhds
  have hw := hw0 t hn.self_of_nhds hD.self_of_nhds
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hW := pow_eq_mul_exp wc C hD.self_of_nhds k
  have hz := mul_ne_zero ha hT0
  obtain ⟨g, hg, hg'⟩ := ei.deriv _ h1.self_of_nhds
  have H := hg.comp t (((wc.deriv _ hD.self_of_nhds hw).comp t
    ((K.hasDerivAt_var hn.self_of_nhds).const_mul a)).const_mul (k : 𝕜)).neg
  refine ⟨by from_hyps, ((H.const_mul (P.pow a k)).mul_const (n⁻¹ * d⁻¹)).congr_deriv ?_⟩
  rw [C.exp_neg, R.exp_int] at hg'
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hg2 : g = -((I.exp (W (a * P.pow t n)) ^ k)⁻¹ * (k * W (a * P.pow t n))⁻¹) := by
    rw [← hg']; field_simp
  rw [hg2, K.pow_int, K.pow_int, hW, mul_zpow, show d + d * W (a * P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, ← hT]
  field_simp

/-- RUBI 8.9 #23, over ℝ. -/
theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads, Heads.productLog, Heads.expIntegralEi],
    fun E hE => rule23_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
        (PowerInv.real E)
      (ProductLogCalc.real (hE.single (by simp [rule23.heads]))) (S8_3.expIntegralEiCalc_real
          (hE.single (by simp [rule23.heads])))
      (fun _ h => h)⟩

/-- RUBI 8.9 #24, in any interpretation with these laws. -/
theorem rule24_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (R :
    PowerInv I P) (Q : RootCalc I) (S : SignCalc I) (hEi : IsErfi I GEi) (wc : ProductLogCalc I W D)
    :
    AntiderivHoldsUnderF I P "x" rule24.conditions rule24.body rule24.result := by
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hEi.head, hEi.dom, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  obtain ⟨j, hj⟩ := ‹∃ j : ℤ, n⁻¹ = j›
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = -k := ⟨-j, by ring⟩
  have hk : n⁻¹ = -(k : 𝕜) := by rw [hj]; push_cast; rfl
  have hp : p = k + 2⁻¹ := by rw [‹p = _›, hk]; ring
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = c * n := ⟨_, rfl⟩
  have hκ : I.lt 0 κ := by rw [hκe]; exact ‹I.lt 0 (c * n)›
  have hnk : n * k = -1 := by 
    have h := mul_inv_cancel₀ hn0
    rw [hk] at h
    linear_combination -h
  have hκp : I.pi * c * n = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  obtain ⟨hq1, hq2⟩ := Q.pi_mul _ hκ
  obtain ⟨hq3, hq4⟩ := Q.pos _ hκ
  have hq5 := Q.sq _ hq3
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  rw [hnk, K.pow_neg_one] at hT
  have hR := root_deriv wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hEi.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := pow_eq_mul_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a ((-k : ℤ) : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c ((-k : ℤ) : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a ((-k : ℤ) : 𝕜) := K.int_defined _ _ ha
  have hdc' : P.powDefined c ((-k : ℤ) : 𝕜) := K.int_defined _ _ hc
  simp only [hj, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      (I.exp (W (a * P.pow t n)) ^ k)⁻¹ := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = -(k * W (a * P.pow t n)) by
      rw [hκe]
      rw [mul_inv, hk]
      field_simp, C.exp_neg, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, zpow_neg, zpow_neg, mul_zpow, hW, mul_zpow, show d + d * W (a *
      P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, ← hT, ← hj]
  field_simp
  ring

/-- RUBI 8.9 #24, over ℝ. -/
theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.erfi, Heads.productLog],
    fun E hE => rule24_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
        (PowerInv.real E) (RootCalc.real E) (SignCalc.real E)
      (IsErfi.real (by simp [rule24.heads]) hE) (ProductLogCalc.real (hE.single (by simp
          [rule24.heads])))⟩

/-- RUBI 8.9 #24, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.erfi, Heads.productLog],
    fun E hE => rule24_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
        (FunCalc.complexWith E) (PowerInv.complex E) (RootCalc.complex E) (SignCalc.complex E)
      (IsErfi.complex (by simp [rule24.heads]) hE) (ProductLogCalc.complex (hE.single (by simp
          [rule24.heads])))⟩

/-- RUBI 8.9 #25, in any interpretation with these laws. -/
theorem rule25_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (R :
    PowerInv I P) (Q : RootCalc I) (S : SignCalc I) (hE : IsErf I GE) (wc : ProductLogCalc I W D) :
    AntiderivHoldsUnderF I P "x" rule25.conditions rule25.body rule25.result := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head, hE.dom, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  obtain ⟨j, hj⟩ := ‹∃ j : ℤ, n⁻¹ = j›
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = -k := ⟨-j, by ring⟩
  have hk : n⁻¹ = -(k : 𝕜) := by rw [hj]; push_cast; rfl
  have hp : p = k + 2⁻¹ := by rw [‹p = _›, hk]; ring
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = -(c * n) := ⟨_, rfl⟩
  have hκ : I.lt 0 κ := by rw [hκe]; exact Q.neg_pos _ ‹I.lt (c * n) 0›
  have hnk : n * k = -1 := by 
    have h := mul_inv_cancel₀ hn0
    rw [hk] at h
    linear_combination -h
  have hκp : -(I.pi * c * n) = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  obtain ⟨hq1, hq2⟩ := Q.pi_mul _ hκ
  obtain ⟨hq3, hq4⟩ := Q.pos _ hκ
  have hq5 := Q.sq _ hq3
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  rw [hnk, K.pow_neg_one] at hT
  have hR := root_deriv wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hE.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := pow_eq_mul_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a ((-k : ℤ) : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c ((-k : ℤ) : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a ((-k : ℤ) : 𝕜) := K.int_defined _ _ ha
  have hdc' : P.powDefined c ((-k : ℤ) : 𝕜) := K.int_defined _ _ hc
  simp only [hj, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      I.exp (W (a * P.pow t n)) ^ k := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = k * W (a * P.pow t n) by
      rw [hκe]
      rw [inv_neg, mul_inv, hk]
      field_simp, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, zpow_neg, zpow_neg, mul_zpow, hW, mul_zpow, show d + d * W (a *
      P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, ← hT, ← hj]
  field_simp
  ring

/-- RUBI 8.9 #25, over ℝ. -/
theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads, Heads.erf, Heads.productLog],
    fun E hE => rule25_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
        (PowerInv.real E) (RootCalc.real E) (SignCalc.real E)
      (IsErf.real (by simp [rule25.heads]) hE) (ProductLogCalc.real (hE.single (by simp
          [rule25.heads])))⟩

/-- RUBI 8.9 #25, over ℂ. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.erf, Heads.productLog],
    fun E hE => rule25_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
        (FunCalc.complexWith E) (PowerInv.complex E) (RootCalc.complex E) (SignCalc.complex E)
      (IsErf.complex (by simp [rule25.heads]) hE) (ProductLogCalc.complex (hE.single (by simp
          [rule25.heads])))⟩

/-- RUBI 8.9 #32 with the added condition, in any interpretation with these laws. -/
theorem rule32_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (wc :
    ProductLogCalc I W D) (gc : OSR.Rubi.S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : GammaPos I P Γ₂ DG)
    (hl : ∀ m a x : 𝕜, (∀ k : ℤ, ¬m = k) → I.lt (a * (m + 1)) 0 → P.powDefined x m → a * x ∈ D →
      I.lt 0 ((-1 + -m) * W (a * x))) :
    AntiderivHoldsUnderF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
        rule32_nondegenerate.result := by
  intro env hcs t hF
  simp [rule32_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head,
    wc.dom, gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "d" = d, env "a" = a at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x m := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ D := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hmi : ∀ k : ℤ, ¬m = k := ‹_›
  have hm : m + 1 ≠ 0 := fun h => hmi (-1) (by push_cast; linear_combination h)
  have h1 : ∀ᶠ x in 𝓝 t, I.lt 0 ((-1 + -m) * W (a * x)) :=
    (hn.and hD).mono fun x h => hl _ _ _ hmi ‹I.lt (a * (m + 1)) 0› h.1 h.2
  have h2 : ∀ᶠ x in 𝓝 t, (-1 + -m) * W (a * x) ∈ DG (m + 1) := h1.mono fun x h => gp.mem _ _ h
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined ((-1 + -m) * W (a * x)) m := h1.mono fun x h => gp.defined _ _
      h
  have h4 : ∀ᶠ x in 𝓝 t, P.pow ((-1 + -m) * W (a * x)) m ≠ 0 := h3.mono fun x h => A.ne_zero _ _ h
  have h6 : ∀ᶠ x in 𝓝 t, (((¬a = 0 ∧ ¬d = 0) ∧ ¬m + 1 = 0) ∧ ¬I.exp (m * W (a * x)) = 0) ∧
      ¬P.pow ((-1 + -m) * W (a * x)) m = 0 ∨ P.powDefined (a * d * (m + 1) * I.exp (m * W (a * x)) *
        P.pow ((-1 + -m) * W (a * x)) m) (-1) :=
    h4.mono fun x h => .inl ⟨⟨⟨⟨ha, hd⟩, hm⟩, C.exp_ne _⟩, h⟩
  have h5 : ∀ᶠ x in 𝓝 t, P.pow x m = P.pow ((-1 + -m) * W (a * x)) m * (I.exp (m * W (a * x)) *
      P.pow (-(a * (m + 1))⁻¹) m) := ((h1.and hn).and hD).mono fun x h => by
    have e : x = (-1 + -m) * W (a * x) * (I.exp (W (a * x)) * -(a * (m + 1))⁻¹) := by
      have := wc.mul_exp _ h.2
      field_simp
      rw [mul_comm x a]
      linear_combination -(m + 1) * this
    have h7 := gp.mul _ (I.exp (W (a * x)) * -(a * (m + 1))⁻¹) m h.1.1 (e ▸ h.1.2)
    rw [← e] at h7
    rw [h7, gp.mul _ _ _ (gp.exp_pos _) (gp.right _ _ _ h.1.1 (e ▸ h.1.2)), (gp.exp _ _).2]
  refine ⟨by from_hyps, ?_⟩
  have hw : W (a * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ h3.self_of_nhds)
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hw
  have ht := right_ne_zero_of_mul hz
  have H := (gp.deriv (m + 1) _ h1.self_of_nhds).comp t
    (((wc.deriv _ hD.self_of_nhds hw).comp t ((hasDerivAt_id' t).const_mul a)).const_mul (-1 + -m))
  refine ((H.mul_const (P.pow (-(a * (m + 1))⁻¹) m * ((m + 1)⁻¹ * (d⁻¹ *
      a⁻¹)))).congr_of_eventuallyEq
    ((h4.and h5).mono fun x h => ?_)).congr_deriv ?_
  · have h0 := h.1
    have hX := C.exp_ne (m * W (a * x))
    simp only [h.2, Function.comp]
    field_simp
  · have hz1 := wc.mul_exp _ hD.self_of_nhds
    have hX := C.exp_ne (W (a * t))
    have hE : I.exp (-((-1 + -m) * W (a * t))) = I.exp (m * W (a * t)) * I.exp (W (a * t)) := by
      rw [← C.exp_add]; congr 1; ring
    rw [h5.self_of_nhds, add_neg_cancel_right, hE,
      show d + d * W (a * t) = d * (1 + W (a * t)) by ring]
    generalize P.pow ((-1 + -m) * W (a * t)) m = u1, P.pow (-(a * (m + 1))⁻¹) m = u4
    field_simp
    linear_combination (1 + m) * u1 * u4 * I.exp (m * W (a * t)) * hz1

/-- RUBI 8.9 #32 with the added condition, over ℝ. -/
theorem rule32_nondegenerate_v2fractional_real : CRule.HoldsFX rule32_nondegenerate.heads
    rule32_nondegenerate .real :=
  ⟨by simp [Supported, rule32_nondegenerate.heads, rule32.heads, Heads.productLog,
      Heads.incompleteGamma],
    fun E hE => rule32_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
        (FunCalc.realWith E)
      (ProductLogCalc.real (hE.single (by simp [rule32_nondegenerate.heads, rule32.heads])))
          (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule32_nondegenerate.heads,
          rule32.heads])))
      (GammaPos.real (hE.single (by simp [rule32_nondegenerate.heads, rule32.heads]))) fun _ _ _ =>
          lt_neg_productLog_arg⟩

/-- RUBI 8.9 #33 with the added condition, in any interpretation with these laws. -/
theorem rule33_nondegenerate_holdsF (K : PowerCalc I P) (L : LogCalc I) (wc : ProductLogCalc I W D)
    (hl : ∀ a n x : 𝕜, I.lt 0 a → (∀ k : ℤ, ¬n = k) → P.powDefined x n → a * P.pow x n ∈ D →
      I.lnDefined (W (a * P.pow x n))) :
    AntiderivHoldsUnderF I P "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
        rule33_nondegenerate.result := by
  intro env hcs t hF
  simp [rule33_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "a" = a, env "n" = n at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (W (a * P.pow x n)) :=
    (hn.and hD).mono fun x h => hl _ _ _ ‹I.lt 0 a› ‹∀ k : ℤ, ¬n = k› h.1 h.2
  have h0 := K.ne_zero _ _ hn.self_of_nhds
  have hw := L.ln_ne _ h1.self_of_nhds
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hw
  have ha := left_ne_zero_of_mul hz
  have hT := right_ne_zero_of_mul hz
  have H := (L.ln _ h1.self_of_nhds).comp t ((wc.deriv _ hD.self_of_nhds hw).comp t
    ((K.hasDerivAt_var hn.self_of_nhds).const_mul a))
  refine ⟨by from_hyps, (H.mul_const (n⁻¹ * d⁻¹)).congr_deriv ?_⟩
  rw [show d + d * W (a * P.pow t n) = d * (1 + W (a * P.pow t n)) by ring]
  field_simp

/-- RUBI 8.9 #33 with the added condition, over ℝ. -/
theorem rule33_nondegenerate_v2fractional_real : CRule.HoldsFX rule33_nondegenerate.heads
    rule33_nondegenerate .real :=
  ⟨by simp [Supported, rule33_nondegenerate.heads, rule33.heads, Heads.productLog],
    fun E hE => rule33_nondegenerate_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)
      (ProductLogCalc.real (hE.single (by simp [rule33_nondegenerate.heads, rule33.heads])))
      fun a n x ha hn hx _ => realProductLog_pos
    (mul_pos ha (Real.rpow_pos_of_pos (hx.resolve_right fun h => h.2.elim hn) _))⟩

/-- RUBI 8.9 #37, in any interpretation with these laws. -/
theorem rule37_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (R : PowerInv I P) (wc
    : ProductLogCalc I W D) (ei : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE) (hDE : ∀ z
    : 𝕜, z ≠ 0 → z ∈ DE) :
    AntiderivHoldsUnderF I P "x" rule37.conditions rule37.body rule37.result := by
  intro env hcs t hF
  simp [rule37, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, ei.head,
    ei.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, p = k›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hk0 : (k : 𝕜) ≠ 0 := ‹_›
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hw0 : ∀ x, P.powDefined x n → a * P.pow x n ∈ D → W (a * P.pow x n) ≠ 0 := fun x h h' =>
    wc.ne_zero _ h' (mul_ne_zero ha (A.ne_zero _ _ h))
  have h1 : ∀ᶠ x in 𝓝 t, -(k * W (a * P.pow x n)) ∈ DE :=
    (hn.and hD).mono fun x h => hDE _ (neg_ne_zero.2 (mul_ne_zero hk0 (hw0 x h.1 h.2)))
  have h2 : P.powDefined a k := K.int_defined _ _ ha
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  have hm := (A.add t m (n * k) (‹∀ᶠ x in 𝓝 t, P.powDefined x m›).self_of_nhds
    (A.mul_int _ _ k hn.self_of_nhds).1).2
  rw [‹m + n * k = -1›, hT, K.pow_neg_one] at hm
  have hT1 := zpow_ne_zero k (A.ne_zero _ _ hn.self_of_nhds)
  have hm' : P.pow t m = t⁻¹ * (P.pow t n ^ k)⁻¹ := by rw [hm]; field_simp
  have hT0 := A.ne_zero _ _ hn.self_of_nhds
  have hw := hw0 t hn.self_of_nhds hD.self_of_nhds
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hW := pow_eq_mul_exp wc C hD.self_of_nhds k
  have hz := mul_ne_zero ha hT0
  obtain ⟨g, hg, hg'⟩ := ei.deriv _ h1.self_of_nhds
  have H := hg.comp t (((wc.deriv _ hD.self_of_nhds hw).comp t
    ((K.hasDerivAt_var hn.self_of_nhds).const_mul a)).const_mul (k : 𝕜)).neg
  refine ⟨by from_hyps, ((H.const_mul (P.pow a k)).mul_const (n⁻¹ * d⁻¹)).congr_deriv ?_⟩
  rw [C.exp_neg, R.exp_int] at hg'
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hg2 : g = -((I.exp (W (a * P.pow t n)) ^ k)⁻¹ * (k * W (a * P.pow t n))⁻¹) := by
    rw [← hg']; field_simp
  rw [hg2, K.pow_int, K.pow_int, hW, mul_zpow, show d + d * W (a * P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, hm']
  field_simp

/-- RUBI 8.9 #37, over ℝ. -/
theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads, Heads.productLog, Heads.expIntegralEi],
    fun E hE => rule37_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
        (PowerInv.real E)
      (ProductLogCalc.real (hE.single (by simp [rule37.heads]))) (S8_3.expIntegralEiCalc_real
          (hE.single (by simp [rule37.heads])))
      (fun _ h => h)⟩

/-- RUBI 8.9 #38, in any interpretation with these laws. -/
theorem rule38_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (R :
    PowerInv I P) (Q : RootCalc I) (S : SignCalc I) (hE : IsErf I GE) (wc : ProductLogCalc I W D) :
    AntiderivHoldsUnderF I P "x" rule38.conditions rule38.body rule38.result := by
  intro env hcs t hF
  simp [rule38, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head, hE.dom, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  obtain ⟨k, hk⟩ := ‹∃ k : ℤ, p + -2⁻¹ = k›
  have hp : p = k + 2⁻¹ := by rw [← hk]; ring
  have hmn : m + n * k = -1 := hk ▸ ‹m + n * (p + -2⁻¹) = -1›
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = c * (k : 𝕜)⁻¹ := ⟨_, rfl⟩
  have hκ : I.lt 0 κ := by rw [hκe]; exact hk ▸ ‹I.lt 0 (c * (p + -2⁻¹)⁻¹)›
  have hk0 : (k : 𝕜) ≠ 0 := fun h => by
    exact Q.ne_of_pos hκ (by rw [hκe, h]; simp)
  have hκp : I.pi * c * (k : 𝕜)⁻¹ = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  obtain ⟨hq1, hq2⟩ := Q.pi_mul _ hκ
  obtain ⟨hq3, hq4⟩ := Q.pos _ hκ
  have hq5 := Q.sq _ hq3
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  have hm := (A.add t m (n * k) (‹∀ᶠ x in 𝓝 t, P.powDefined x m›).self_of_nhds
    (A.mul_int _ _ k hn.self_of_nhds).1).2
  rw [hmn, hT, K.pow_neg_one] at hm
  have hT0 := zpow_ne_zero k (A.ne_zero _ _ hn.self_of_nhds)
  have hm' : P.pow t m = t⁻¹ * (P.pow t n ^ k)⁻¹ := by rw [hm]; field_simp
  have hR := root_deriv wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hE.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := pow_eq_mul_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a (k : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c (k : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a (k : 𝕜) := K.int_defined _ _ ha
  have hdc' : P.powDefined c (k : 𝕜) := K.int_defined _ _ hc
  simp only [hk, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      I.exp (W (a * P.pow t n)) ^ k := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = k * W (a * P.pow t n) by
      rw [hκe]
      field_simp, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, mul_zpow, hW, mul_zpow, show d + d * W (a * P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, hm']
  field_simp
  ring

/-- RUBI 8.9 #38, over ℝ. -/
theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads, Heads.erf, Heads.productLog],
    fun E hE => rule38_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
        (PowerInv.real E) (RootCalc.real E) (SignCalc.real E)
      (IsErf.real (by simp [rule38.heads]) hE) (ProductLogCalc.real (hE.single (by simp
          [rule38.heads])))⟩

/-- RUBI 8.9 #38, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads, Heads.erf, Heads.productLog],
    fun E hE => rule38_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
        (FunCalc.complexWith E) (PowerInv.complex E) (RootCalc.complex E) (SignCalc.complex E)
      (IsErf.complex (by simp [rule38.heads]) hE) (ProductLogCalc.complex (hE.single (by simp
          [rule38.heads])))⟩

/-- RUBI 8.9 #39, in any interpretation with these laws. -/
theorem rule39_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (R :
    PowerInv I P) (Q : RootCalc I) (S : SignCalc I) (hEi : IsErfi I GEi) (wc : ProductLogCalc I W D)
    :
    AntiderivHoldsUnderF I P "x" rule39.conditions rule39.body rule39.result := by
  intro env hcs t hF
  simp [rule39, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hEi.head, hEi.dom, wc.head,
    wc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * P.pow x n ∈ D := ‹_›
  have hcW : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * P.pow x n)) p := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  obtain ⟨k, hk⟩ := ‹∃ k : ℤ, p + -2⁻¹ = k›
  have hp : p = k + 2⁻¹ := by rw [← hk]; ring
  have hmn : m + n * k = -1 := hk ▸ ‹m + n * (p + -2⁻¹) = -1›
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = -(c * (k : 𝕜)⁻¹) := ⟨_, rfl⟩
  have hκ : I.lt 0 κ := by rw [hκe]; exact Q.neg_pos _ (hk ▸ ‹I.lt (c * (p + -2⁻¹)⁻¹) 0›)
  have hk0 : (k : 𝕜) ≠ 0 := fun h => by
    exact Q.ne_of_pos hκ (by rw [hκe, h]; simp)
  have hκp : -(I.pi * c * (k : 𝕜)⁻¹) = I.pi * κ := by rw [hκe]; ring
  subst hp
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (c * W (a * P.pow x n)) 2 :=
    hcW.mono fun x h => (R.half _ _ h).1
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  obtain ⟨hq1, hq2⟩ := Q.pi_mul _ hκ
  obtain ⟨hq3, hq4⟩ := Q.pos _ hκ
  have hq5 := Q.sq _ hq3
  have hT := (A.mul_int _ _ k hn.self_of_nhds).2
  have hm := (A.add t m (n * k) (‹∀ᶠ x in 𝓝 t, P.powDefined x m›).self_of_nhds
    (A.mul_int _ _ k hn.self_of_nhds).1).2
  rw [hmn, hT, K.pow_neg_one] at hm
  have hT0 := zpow_ne_zero k (A.ne_zero _ _ hn.self_of_nhds)
  have hm' : P.pow t m = t⁻¹ * (P.pow t n ^ k)⁻¹ := by rw [hm]; field_simp
  have hR := root_deriv wc K Q hn.self_of_nhds hD.self_of_nhds hcW.self_of_nhds hr.self_of_nhds
  have hE := hEi.comp (hR.mul_const (I.root κ 2)⁻¹)
  beta_reduce at hE
  have hW := pow_eq_mul_exp wc C hD.self_of_nhds k
  have hx := (R.half _ _ hcW.self_of_nhds).2
  have hrr := Q.sq _ hr.self_of_nhds
  have hw := wc.one_add_ne _ hD.self_of_nhds
  have hw0 := wc.ne_zero _ hD.self_of_nhds (mul_ne_zero ha (A.ne_zero _ _ hn.self_of_nhds))
  have hS := S.rootPi_ne
  have hX := zpow_ne_zero k (C.exp_ne (W (a * P.pow t n)))
  have hk1 := zpow_ne_zero k ha
  have hk2 := zpow_ne_zero k hc
  have hda : ¬P.pow a (k : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ ha
  have hdc : ¬P.pow c (k : 𝕜) = 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  have hda' : P.powDefined a (k : 𝕜) := K.int_defined _ _ ha
  have hdc' : P.powDefined c (k : 𝕜) := K.int_defined _ _ hc
  simp only [hk, hκp, ← hκe]
  refine ⟨by from_hyps, ?_⟩
  have hexp : I.exp ((I.root (c * W (a * P.pow t n)) 2 * (I.root κ 2)⁻¹) ^ 2) =
      (I.exp (W (a * P.pow t n)) ^ k)⁻¹ := by
    rw [mul_pow, inv_pow, hrr, hq5, show c * W (a * P.pow t n) * κ⁻¹ = -(k * W (a * P.pow t n)) by
      rw [hκe]
      field_simp, C.exp_neg, R.exp_int]
  rw [hexp] at hE
  deriv_sum
  rw [hx, hq2, K.pow_int, K.pow_int, mul_zpow, hW, mul_zpow, show d + d * W (a * P.pow t n) =
    d * (1 + W (a * P.pow t n)) by ring, hm']
  field_simp
  ring

/-- RUBI 8.9 #39, over ℝ. -/
theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads, Heads.erfi, Heads.productLog],
    fun E hE => rule39_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
        (PowerInv.real E) (RootCalc.real E) (SignCalc.real E)
      (IsErfi.real (by simp [rule39.heads]) hE) (ProductLogCalc.real (hE.single (by simp
          [rule39.heads])))⟩

/-- RUBI 8.9 #39, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads, Heads.erfi, Heads.productLog],
    fun E hE => rule39_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
        (FunCalc.complexWith E) (PowerInv.complex E) (RootCalc.complex E) (SignCalc.complex E)
      (IsErfi.complex (by simp [rule39.heads]) hE) (ProductLogCalc.complex (hE.single (by simp
          [rule39.heads])))⟩

/-- RUBI 8.9 #42 with the added condition, in any interpretation with these laws. -/
theorem rule42_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (wc :
    ProductLogCalc I W D) (gc : OSR.Rubi.S8_6.IncompleteGammaCalc I Γ₂ DG) (gp : GammaPos I P Γ₂ DG)
    (hl : ∀ m a x : 𝕜, (∀ k : ℤ, ¬m = k) → I.lt (a * (m + 1)) 0 → P.powDefined x m → a * x ∈ D →
      I.lt 0 ((-1 + -m) * W (a * x))) :
    AntiderivHoldsUnderF I P "x" rule42_nondegenerate.conditions rule42_nondegenerate.body
        rule42_nondegenerate.result := by
  intro env hcs t hF
  simp [rule42_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head,
    wc.dom, gc.head, gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x m := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ D := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c * W (a * x)) p := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hmi : ∀ k : ℤ, ¬m = k := ‹_›
  have hm : m + 1 ≠ 0 := fun h => hmi (-1) (by push_cast; linear_combination h)
  have h1 : ∀ᶠ x in 𝓝 t, I.lt 0 ((-1 + -m) * W (a * x)) :=
    (hn.and hD).mono fun x h => hl _ _ _ hmi ‹I.lt (a * (m + 1)) 0› h.1 h.2
  have h2 : ∀ᶠ x in 𝓝 t, (-1 + -m) * W (a * x) ∈ DG (m + p + 1) := h1.mono fun x h => gp.mem _ _ h
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined ((-1 + -m) * W (a * x)) (m + p) := h1.mono fun x h =>
      gp.defined _ _ h
  have h4 : ∀ᶠ x in 𝓝 t, P.pow ((-1 + -m) * W (a * x)) (m + p) ≠ 0 := h3.mono fun x h => A.ne_zero _
      _ h
  have h6 : ∀ᶠ x in 𝓝 t, (((¬a = 0 ∧ ¬d = 0) ∧ ¬m + 1 = 0) ∧ ¬I.exp (m * W (a * x)) = 0) ∧
      ¬P.pow ((-1 + -m) * W (a * x)) (m + p) = 0 ∨ P.powDefined (a * d * (m + 1) * I.exp (m * W (a *
          x)) *
        P.pow ((-1 + -m) * W (a * x)) (m + p)) (-1) :=
    h4.mono fun x h => .inl ⟨⟨⟨⟨ha, hd⟩, hm⟩, C.exp_ne _⟩, h⟩
  have h5 : ∀ᶠ x in 𝓝 t, P.pow x m = P.pow ((-1 + -m) * W (a * x)) m * (I.exp (m * W (a * x)) *
      P.pow (-(a * (m + 1))⁻¹) m) := ((h1.and hn).and hD).mono fun x h => by
    have e : x = (-1 + -m) * W (a * x) * (I.exp (W (a * x)) * -(a * (m + 1))⁻¹) := by
      have := wc.mul_exp _ h.2
      field_simp
      rw [mul_comm x a]
      linear_combination -(m + 1) * this
    have h7 := gp.mul _ (I.exp (W (a * x)) * -(a * (m + 1))⁻¹) m h.1.1 (e ▸ h.1.2)
    rw [← e] at h7
    rw [h7, gp.mul _ _ _ (gp.exp_pos _) (gp.right _ _ _ h.1.1 (e ▸ h.1.2)), (gp.exp _ _).2]
  have h8 : ∀ᶠ x in 𝓝 t, P.pow (c * W (a * x)) p =
      P.pow ((-1 + -m) * W (a * x)) p * P.pow (-(c * (m + 1)⁻¹)) p := (h1.and hp).mono fun x h => by
    have e : c * W (a * x) = (-1 + -m) * W (a * x) * -(c * (m + 1)⁻¹) := by field_simp; ring
    rw [e, gp.mul _ _ _ h.1 (e ▸ h.2)]
  have h9 : ∀ᶠ x in 𝓝 t, P.pow ((-1 + -m) * W (a * x)) (m + p) =
      P.pow ((-1 + -m) * W (a * x)) m * P.pow ((-1 + -m) * W (a * x)) p := h1.mono fun x h =>
    (A.add _ _ _ (gp.defined _ _ h) (gp.defined _ _ h)).2
  refine ⟨by from_hyps, ?_⟩
  have hw : W (a * t) ≠ 0 := right_ne_zero_of_mul (K.ne_zero _ _ h3.self_of_nhds)
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hw
  have ht := right_ne_zero_of_mul hz
  have H := (gp.deriv (m + p + 1) _ h1.self_of_nhds).comp t
    (((wc.deriv _ hD.self_of_nhds hw).comp t ((hasDerivAt_id' t).const_mul a)).const_mul (-1 + -m))
  refine ((H.mul_const (P.pow (-(a * (m + 1))⁻¹) m * P.pow (-(c * (m + 1)⁻¹)) p * ((m + 1)⁻¹ * (d⁻¹
      * a⁻¹)))).congr_of_eventuallyEq
    ((h4.and (h5.and (h8.and h9))).mono fun x h => ?_)).congr_deriv ?_
  · have h0 := h.1
    have hX := C.exp_ne (m * W (a * x))
    rw [h.2.2.2] at h0
    have hq1 := left_ne_zero_of_mul h0
    have hq2 := right_ne_zero_of_mul h0
    simp only [h.2.1, h.2.2.1, h.2.2.2, Function.comp]
    field_simp
  · have hz1 := wc.mul_exp _ hD.self_of_nhds
    have hX := C.exp_ne (W (a * t))
    have hE : I.exp (-((-1 + -m) * W (a * t))) = I.exp (m * W (a * t)) * I.exp (W (a * t)) := by
      rw [← C.exp_add]; congr 1; ring
    rw [h5.self_of_nhds, h8.self_of_nhds, add_neg_cancel_right, h9.self_of_nhds, hE,
      show d + d * W (a * t) = d * (1 + W (a * t)) by ring]
    generalize P.pow ((-1 + -m) * W (a * t)) m = u1, P.pow ((-1 + -m) * W (a * t)) p = u2, P.pow
        (-(c * (m + 1)⁻¹)) p = u3, P.pow (-(a * (m + 1))⁻¹) m = u4
    field_simp
    linear_combination (1 + m) * u1 * u4 * u2 * u3 * I.exp (m * W (a * t)) * hz1

/-- RUBI 8.9 #42 with the added condition, over ℝ. -/
theorem rule42_nondegenerate_v2fractional_real : CRule.HoldsFX rule42_nondegenerate.heads
    rule42_nondegenerate .real :=
  ⟨by simp [Supported, rule42_nondegenerate.heads, rule42.heads, Heads.productLog,
      Heads.incompleteGamma],
    fun E hE => rule42_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
        (FunCalc.realWith E)
      (ProductLogCalc.real (hE.single (by simp [rule42_nondegenerate.heads, rule42.heads])))
          (S8_6.IncompleteGammaCalc.real (hE.single (by simp [rule42_nondegenerate.heads,
          rule42.heads])))
      (GammaPos.real (hE.single (by simp [rule42_nondegenerate.heads, rule42.heads]))) fun _ _ _ =>
          lt_neg_productLog_arg⟩

end

end OSR.Rubi.S8_9
