module

public import OSR.Rubi.C9.S9_3.Stated4
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: substitutions `y = v(x)^A w(x)^B` for two unknown functions -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule29_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals rule29.substs := by
  refine L.subst_two_functions rd (fun env => 1) (fun env => 1) (fun env => env "k")
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rule29] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "m" = m at *
    have hv := h.2.1.1.2
    have hw := h.2.1.2.2
    have pv : P.powDefined v 1 ∧ P.pow v 1 = v := L.pow_one_exponent (L.pow.ne_zero _ _ hv)
    have pw : P.powDefined w 1 ∧ P.pow w 1 = w := L.pow_one_exponent (L.pow.ne_zero _ _ hw)
    obtain ⟨d, e⟩ := L.pow_product hc.1 pv.1 pw.1 (p := p) (q := p) (one_mul p).symm (one_mul p).symm
    have e2 : a + b * P.pow v p * P.pow w p = a + b * P.pow (P.pow v (1) * P.pow w (1)) (p) := by
      rw [e, mul_assoc]
    rw [e2] at h ⊢
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hv)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hw)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, by tauto, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2]
    linear_combination -k * M * w * v' * i1 - k * M * v * w' * i2
  · read_powers at h ⊢
    open_powers L
  · rw [rule29] at hc ⊢
    read_powers at hc ⊢

theorem rule30_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals rule30.substs := by
  refine L.subst_two_functions rd (fun env => env "r" + 1) (fun env => 1) (fun env => env "k" * env "p" * (env "r" + 1)⁻¹)
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rule30] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r at *
    obtain ⟨hpq, hr, ⟨-, hN⟩, -⟩ := hc
    have r1 : r + 1 ≠ 0 := fun h => hr (by linear_combination h)
    have hv := h.2.2
    have hw := h.1.2.1.2.2
    have pv := L.pow_succ_exponent hv
    have pw : P.powDefined w 1 ∧ P.pow w 1 = w := L.pow_one_exponent (L.pow.ne_zero _ _ hw)
    have hq : q = (1) * (p * (r + 1)⁻¹) := by
      field_simp
      linear_combination -hpq
    have hp : p = (r + 1) * (p * (r + 1)⁻¹) := by field_simp
    obtain ⟨d, e⟩ := L.pow_product hN pv.1 pw.1 (p := p) (q := q) hp hq
    have e2 : a + b * P.pow v p * P.pow w q = a + b * P.pow (P.pow v (r + 1) * P.pow w (1)) (p * (r + 1)⁻¹) := by
      rw [e, mul_assoc]
    rw [e2] at h ⊢
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hv)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hw)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, by tauto, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2]
    linear_combination k * M * P.pow v r * 1 * (w * v' * hp + v * w' * hq - p * (r + 1)⁻¹ * ((r + 1) * w * v' * i1 + (1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rule30] at hc ⊢
    read_powers at hc ⊢
    exact fun h => hc.2.1 (by linear_combination h)

theorem rule31_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals rule31.substs := by
  refine L.subst_two_functions rd (fun env => env "r" + 1) (fun env => env "s" + 1) (fun env => env "k" * env "p" * (env "r" + 1)⁻¹)
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rule31] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r, env "s" = s at *
    obtain ⟨hpq, hr, ⟨-, hN⟩, -⟩ := hc
    have r1 : r + 1 ≠ 0 := fun h => hr (by linear_combination h)
    have hv := h.1.2.2
    have hw := h.2.2
    have pv := L.pow_succ_exponent hv
    have pw := L.pow_succ_exponent hw
    have hq : q = (s + 1) * (p * (r + 1)⁻¹) := by
      field_simp
      linear_combination -hpq
    have hp : p = (r + 1) * (p * (r + 1)⁻¹) := by field_simp
    obtain ⟨d, e⟩ := L.pow_product hN pv.1 pw.1 (p := p) (q := q) hp hq
    have e2 : a + b * P.pow v p * P.pow w q = a + b * P.pow (P.pow v (r + 1) * P.pow w (s + 1)) (p * (r + 1)⁻¹) := by
      rw [e, mul_assoc]
    rw [e2] at h ⊢
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hv)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hw)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, by tauto, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2]
    linear_combination k * M * P.pow v r * P.pow w s * (w * v' * hp + v * w' * hq - p * (r + 1)⁻¹ * ((r + 1) * w * v' * i1 + (s + 1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rule31] at hc ⊢
    read_powers at hc ⊢
    exact fun h => hc.2.1 (by linear_combination h)

theorem rule34_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals rule34.substs := by
  refine L.subst_two_functions rd (fun env => env "m" * env "p" + env "r" + 1) (fun env => 1) (fun env => -1 * env "k" * env "q")
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rule34] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r at *
    obtain ⟨hpq, hN, hm, -⟩ := hc
    have hvp : P.powDefined v p := h.1.2.1.1.2
    have hwq : P.powDefined w q := h.1.2.1.2.2
    have hM := h.1.2.2
    have hvr : P.powDefined v r := h.2.2
    have hA := L.pow_pow_mul hm hvp hvr rfl
    have pv := L.pow_succ_exponent hA.1
    have pw : P.powDefined w 1 ∧ P.pow w 1 = w := L.pow_one_exponent (L.pow.ne_zero _ _ hwq)
    have hp : -p = (m * p + r + 1) * (q) := by
      linear_combination -hpq
    have hq : q = (1) * (q) := by ring
    obtain ⟨d, e⟩ := L.pow_product hN pv.1 pw.1 hp hq
    have v0 := L.alg.ne_zero _ _ hvp
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow v p * (a + b * P.pow (P.pow v (m * p + r + 1) * P.pow w (1)) (q)) := by
      rw [e, (L.opposite hvp rfl).2]
      field_simp
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := L.int_pow_factor hm hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, ⟨d, f1⟩, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow v p) m = Z
    linear_combination k * M * Z * P.pow v r * (-w * v' * hp - v * w' * hq + q * ((m * p + r + 1) * w * v' * i1 + (1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rule34] at hc ⊢
    read_powers at hc ⊢

theorem rule35_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals rule35.substs := by
  refine L.subst_two_functions rd (fun env => env "m" * env "p" + 1) (fun env => env "s" + 1) (fun env => -1 * env "k" * env "q" * (env "s" + 1)⁻¹)
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rule35] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "s" = s at *
    obtain ⟨hpq, hs, ⟨-, hN⟩, hm, -⟩ := hc
    have s1 : s + 1 ≠ 0 := fun h => hs (by linear_combination h)
    have hvp : P.powDefined v p := h.1.2.1.1.2
    have hwq : P.powDefined w q := h.1.2.1.2.2
    have hM := h.1.2.2
    have hA := L.pow_pow_mul (e := m * p) hm hvp (L.pow_zero_exponent (L.pow.ne_zero _ _ hvp)).1 (add_zero _).symm
    rw [(L.pow_zero_exponent (L.pow.ne_zero _ _ hvp)).2, mul_one] at hA
    have pv := L.pow_succ_exponent hA.1
    have hw : P.powDefined w s := h.2.2
    have pw := L.pow_succ_exponent hw
    have hp : -p = (m * p + 1) * (q * (s + 1)⁻¹) := by
      field_simp
      linear_combination -hpq
    have hq : q = (s + 1) * (q * (s + 1)⁻¹) := by field_simp
    obtain ⟨d, e⟩ := L.pow_product hN pv.1 pw.1 hp hq
    have v0 := L.alg.ne_zero _ _ hvp
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow v p * (a + b * P.pow (P.pow v (m * p + 1) * P.pow w (s + 1)) (q * (s + 1)⁻¹)) := by
      rw [e, (L.opposite hvp rfl).2]
      field_simp
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := L.int_pow_factor hm hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, ⟨⟨s1, d⟩, f1⟩, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow v p) m = Z
    linear_combination k * M * Z * P.pow w s * (-w * v' * hp - v * w' * hq + q * (s + 1)⁻¹ * ((m * p + 1) * w * v' * i1 + (s + 1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rule35] at hc ⊢
    read_powers at hc ⊢
    exact fun h => hc.2.1 (by linear_combination h)

theorem rule36_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals rule36.substs := by
  refine L.subst_two_functions rd (fun env => env "m" * env "p" + env "r" + 1) (fun env => env "s" + 1) (fun env => -1 * env "k" * env "q" * (env "s" + 1)⁻¹)
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rule36] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r, env "s" = s at *
    obtain ⟨hpq, hs, ⟨-, hN⟩, hm, -⟩ := hc
    have s1 : s + 1 ≠ 0 := fun h => hs (by linear_combination h)
    have hvp : P.powDefined v p := h.1.1.2.1.1.2
    have hwq : P.powDefined w q := h.1.1.2.1.2.2
    have hM := h.1.1.2.2
    have hvr : P.powDefined v r := h.1.2.2
    have hA := L.pow_pow_mul hm hvp hvr rfl
    have pv := L.pow_succ_exponent hA.1
    have hw : P.powDefined w s := h.2.2
    have pw := L.pow_succ_exponent hw
    have hp : -p = (m * p + r + 1) * (q * (s + 1)⁻¹) := by
      field_simp
      linear_combination -hpq
    have hq : q = (s + 1) * (q * (s + 1)⁻¹) := by field_simp
    obtain ⟨d, e⟩ := L.pow_product hN pv.1 pw.1 hp hq
    have v0 := L.alg.ne_zero _ _ hvp
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow v p * (a + b * P.pow (P.pow v (m * p + r + 1) * P.pow w (s + 1)) (q * (s + 1)⁻¹)) := by
      rw [e, (L.opposite hvp rfl).2]
      field_simp
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := L.int_pow_factor hm hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, ⟨⟨s1, d⟩, f1⟩, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow v p) m = Z
    linear_combination k * M * Z * P.pow v r * P.pow w s * (-w * v' * hp - v * w' * hq + q * (s + 1)⁻¹ * ((m * p + r + 1) * w * v' * i1 + (s + 1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rule36] at hc ⊢
    read_powers at hc ⊢
    exact fun h => hc.2.1 (by linear_combination h)

theorem rule32_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivSubstHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals rule32.substs := by
  refine L.subst_two_functions rd (fun env => 1) (fun env => env "m" * env "q" + 1) (fun env => env "k" * env "p")
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rule32] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m at *
    obtain ⟨hpq, hN, hm, -⟩ := hc
    have hvp : P.powDefined v p := h.2.1.1.2
    have hwq : P.powDefined w q := h.2.1.2.2
    have hM := h.2.2
    have hA := L.pow_pow_mul (e := m * q) hm hwq (L.pow_zero_exponent (L.pow.ne_zero _ _ hwq)).1 (add_zero _).symm
    rw [(L.pow_zero_exponent (L.pow.ne_zero _ _ hwq)).2, mul_one] at hA
    have pw := L.pow_succ_exponent hA.1
    have pv : P.powDefined v 1 ∧ P.pow v 1 = v := L.pow_one_exponent (L.pow.ne_zero _ _ hvp)
    have hq : -q = (m * q + 1) * p := by linear_combination -hpq
    obtain ⟨d, e⟩ := L.pow_product hN pv.1 pw.1 (one_mul p).symm hq
    have w0 := L.alg.ne_zero _ _ hwq
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow w q * (b + a * P.pow (P.pow v 1 * P.pow w (m * q + 1)) p) := by
      rw [e, (L.opposite hwq rfl).2]
      field_simp
      ring
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := L.int_pow_factor hm hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pv.2, and_true]; tauto, ⟨d, f1⟩, ?_⟩
    generalize P.pow (b + a * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow w q) m = Z
    linear_combination k * M * Z * (v * w' * hq - p * (w * v' * i1 + (m * q + 1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rule32] at hc ⊢
    read_powers at hc ⊢

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads, Heads.derivative], fun E hE =>
    rule29_near (.realWith E) (readsDerivative_real (by simp [rule29.heads]) hE)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads, Heads.derivative], fun E hE =>
    rule29_near (.complexWith E) (readsDerivative_complex (by simp [rule29.heads]) hE)⟩

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads, Heads.derivative], fun E hE =>
    rule30_near (.realWith E) (readsDerivative_real (by simp [rule30.heads]) hE)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads, Heads.derivative], fun E hE =>
    rule30_near (.complexWith E) (readsDerivative_complex (by simp [rule30.heads]) hE)⟩

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads, Heads.derivative], fun E hE =>
    rule31_near (.realWith E) (readsDerivative_real (by simp [rule31.heads]) hE)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads, Heads.derivative], fun E hE =>
    rule31_near (.complexWith E) (readsDerivative_complex (by simp [rule31.heads]) hE)⟩

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads, Heads.derivative], fun E hE =>
    rule32_near (.realWith E) (readsDerivative_real (by simp [rule32.heads]) hE)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads, Heads.derivative], fun E hE =>
    rule32_near (.complexWith E) (readsDerivative_complex (by simp [rule32.heads]) hE)⟩

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.derivative], fun E hE =>
    rule34_near (.realWith E) (readsDerivative_real (by simp [rule34.heads]) hE)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.derivative], fun E hE =>
    rule34_near (.complexWith E) (readsDerivative_complex (by simp [rule34.heads]) hE)⟩

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads, Heads.derivative], fun E hE =>
    rule35_near (.realWith E) (readsDerivative_real (by simp [rule35.heads]) hE)⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads, Heads.derivative], fun E hE =>
    rule35_near (.complexWith E) (readsDerivative_complex (by simp [rule35.heads]) hE)⟩

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads, Heads.derivative], fun E hE =>
    rule36_near (.realWith E) (readsDerivative_real (by simp [rule36.heads]) hE)⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads, Heads.derivative], fun E hE =>
    rule36_near (.complexWith E) (readsDerivative_complex (by simp [rule36.heads]) hE)⟩

end

end OSR.Rubi.S9_3
