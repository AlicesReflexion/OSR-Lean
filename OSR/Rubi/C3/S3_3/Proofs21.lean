module

public import OSR.Rubi.C3.S3_3.Stated8
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: the product of two logarithms over ℝ

`product_deriv` differentiates RUBI's result for any pair of functions with the derivatives of `Li₂` and `Li₃` in the
place of the polylogarithms. `polyLogPair` and `reflectedPair` are two such pairs, for `z < 1` and for `z > 0`. -/

namespace OSR.Rubi.S3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "Li" => Heads.realPolyLog

/-- `g₂` and `g₃` have the derivatives of `Li₂` and `Li₃` at `z`, with the logarithm of an absolute value. -/
def LogPair (g₂ g₃ : ℝ → ℝ) (z : ℝ) : Prop :=
  HasDerivAt g₂ (-Real.log (1 + -z) * z⁻¹) z ∧ HasDerivAt g₃ (g₂ z * z⁻¹) z

theorem deriv_li_two {z : ℝ} (h : z < 1) (h0 : z ≠ 0) : HasDerivAt (Li 2) (-Real.log (1 + -z) * z⁻¹) z := by
  refine (Heads.hasDerivAt_realPolyLog 2 h h0).congr_deriv ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Heads.realPolyLog_one h, div_eq_mul_inv, sub_eq_add_neg]

theorem deriv_li_three {z : ℝ} (h : z < 1) (h0 : z ≠ 0) : HasDerivAt (Li 3) (Li 2 z * z⁻¹) z := by
  refine (Heads.hasDerivAt_realPolyLog 3 h h0).congr_deriv ?_
  rw [show (3 : ℝ) - 1 = 2 by norm_num, div_eq_mul_inv]

theorem polyLogPair {z : ℝ} (h : z < 1) (h0 : z ≠ 0) : LogPair (Li 2) (Li 3) z := ⟨deriv_li_two h h0, deriv_li_three h h0⟩

theorem one_sub_inv_lt {z : ℝ} (h : 0 < z) : 1 + -z⁻¹ < 1 := by linarith [inv_pos.2 h]

theorem deriv_one_sub (z : ℝ) : HasDerivAt (fun z : ℝ => 1 + -z) (-1) z := (hasDerivAt_id' z).fun_neg.const_add 1

theorem deriv_one_sub_inv {z : ℝ} (h : z ≠ 0) : HasDerivAt (fun z : ℝ => 1 + -z⁻¹) (z⁻¹ * z⁻¹) z :=
  ((hasDerivAt_inv h).fun_neg.const_add 1).congr_deriv (by field_simp)

/-- **Landen's identity** for the dilogarithm. -/
theorem li_two_landen {z : ℝ} (h : 0 < z) : Li 2 (1 + -z⁻¹) = -Li 2 (1 + -z) + -(2⁻¹ * Real.log z ^ 2) := by
  have D : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun z => Li 2 (1 + -z⁻¹) + Li 2 (1 + -z) + 2⁻¹ * Real.log z ^ 2) 0 s := by
    intro s hs
    have s0 : s ≠ 0 := (show 0 < s from hs).ne'
    have hl := ((Real.hasDerivAt_log s0).fun_pow 2).const_mul (2⁻¹ : ℝ)
    by_cases h1 : s = 1
    · subst h1
      have h2 : HasDerivAt (Li 2) (deriv (Li 2) 0) 0 := by
        have h := (Heads.differentiableAt_complexPolyLog (2 : ℝ)
          (Heads.ofReal_mem_polyLogPlane.2 zero_lt_one)).hasDerivAt.real_of_complex
        exact DifferentiableAt.hasDerivAt h.differentiableAt
      have z1 : (1 : ℝ) + -1⁻¹ = 0 := by norm_num
      have z2 : (1 : ℝ) + -1 = 0 := by norm_num
      have h3 := HasDerivAt.comp (h₂ := Li 2) (1 : ℝ) (h₂' := deriv (Li 2) 0) (by rw [z1]; exact h2) (deriv_one_sub_inv one_ne_zero)
      have h4 := HasDerivAt.comp (h₂ := Li 2) (1 : ℝ) (h₂' := deriv (Li 2) 0) (by rw [z2]; exact h2) (deriv_one_sub 1)
      exact ((h3.fun_add h4).fun_add hl).congr_deriv (by simp)
    · have e1 : 1 + -s ≠ 0 := fun h => h1 (by linarith)
      have e2 : 1 + -s⁻¹ ≠ 0 := fun h => h1 (inv_eq_one.1 (by linarith))
      have h3 := (deriv_li_two (one_sub_inv_lt hs) e2).comp s (deriv_one_sub_inv s0)
      have h4 := (deriv_li_two (z := 1 + -s) (by linarith [show 0 < s from hs]) e1).comp s (deriv_one_sub s)
      refine ((h3.fun_add h4).fun_add hl).congr_deriv ?_
      have e3 : -1 + s ≠ 0 := fun h => h1 (by linarith)
      have e4 : (1 + -s⁻¹) = (-1 + s) * s⁻¹ := by field_simp; ring
      have e5 : 1 + -s = -(-1 + s) := by ring
      rw [show 1 + -(1 + -s⁻¹) = s⁻¹ by ring, show 1 + -(1 + -s) = s by ring, Real.log_inv, e4, e5]
      generalize Real.log s = l
      generalize hw : -1 + s = w at *
      obtain rfl : s = w + 1 := by linarith
      field_simp
      ring
  have h1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (D s hs).differentiableAt.differentiableWithinAt) (fun s hs => (D s hs).deriv) h
    (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos)
  simp [Heads.realPolyLog_zero_right] at h1
  linarith

/-- For `z > 0`, on both sides of `z = 1`. -/
theorem reflectedPair {z : ℝ} (h : 0 < z) (h1 : 1 + -z ≠ 0) :
    LogPair (fun z => -Li 2 (1 + -z) + -(Real.log z * Real.log (1 + -z)))
      (fun z => -Li 3 (1 + -z) + -Li 3 (1 + -z⁻¹) + (6⁻¹ * Real.log z ^ 3 + -(2⁻¹ * Real.log z ^ 2 * Real.log (1 + -z))))
      z := by
  have z0 := h.ne'
  have e2 : 1 + -z⁻¹ = -(1 + -z) * z⁻¹ := by field_simp; ring
  have e3 : 1 + -z⁻¹ ≠ 0 := by rw [e2]; exact mul_ne_zero (neg_ne_zero.2 h1) (inv_ne_zero z0)
  have hl := Real.hasDerivAt_log z0
  have hm := chain (f := fun z => 1 + -z) (Real.hasDerivAt_log h1) (deriv_one_sub z)
  have a2 := (deriv_li_two (z := 1 + -z) (by linarith) h1).comp z (deriv_one_sub z)
  have a3 := (deriv_li_three (z := 1 + -z) (by linarith) h1).comp z (deriv_one_sub z)
  have b3 := (deriv_li_three (one_sub_inv_lt h) e3).comp z (deriv_one_sub_inv z0)
  refine ⟨(a2.fun_neg.fun_add (hl.fun_mul hm).fun_neg).congr_deriv ?_, ((a3.fun_neg.fun_add b3.fun_neg).fun_add
    (((hl.fun_pow 3).const_mul (6⁻¹ : ℝ)).fun_add
      (((hl.fun_pow 2).const_mul (2⁻¹ : ℝ)).fun_mul hm).fun_neg)).congr_deriv ?_⟩
  · rw [show 1 + -(1 + -z) = z by ring]
    ring
  · beta_reduce
    rw [li_two_landen h, e2]
    generalize Real.log (1 + -z) = m, Real.log z = l, Li 2 (1 + -z) = k
    generalize hw : 1 + -z = w at *
    obtain rfl : z = 1 - w := by linarith
    field_simp
    ring

theorem LogPair.comp {g₂ g₃ f : ℝ → ℝ} {ρ t : ℝ} (h : LogPair g₂ g₃ (f t)) (h0 : f t ≠ 0)
    (hf : HasDerivAt f (f t * ρ) t) : HasDerivAt (fun x => g₂ (f x)) (-Real.log (1 + -f t) * ρ) t ∧
      HasDerivAt (fun x => g₃ (f x)) (g₂ (f t) * ρ) t :=
  ⟨(h.1.comp t hf).congr_deriv (by field_simp), (h.2.comp t hf).congr_deriv (by field_simp)⟩

theorem deriv_log_of_logDeriv {f : ℝ → ℝ} {ρ t : ℝ} (hf : HasDerivAt f (f t * ρ) t) (h0 : f t ≠ 0) :
    HasDerivAt (fun x => Real.log (f x)) ρ t :=
  (chain (f := f) (Real.hasDerivAt_log h0) hf).congr_deriv (by field_simp)

/-- The derivative of RUBI's result, for any pairs in the place of the polylogarithms. -/
theorem product_deriv {a b c d t : ℝ} {u₂ u₃ v₂ v₃ w₂ w₃ z₂ z₃ : ℝ → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hD : b * c + -(a * d) ≠ 0) (ht : t ≠ 0) (hA : a + b * t ≠ 0) (hC : c + d * t ≠ 0)
    (hu : LogPair u₂ u₃ (1 + b * t * a⁻¹)) (hv : LogPair v₂ v₃ (1 + d * t * c⁻¹))
    (hw : LogPair w₂ w₃ (d * (a + b * t) * (b * (c + d * t))⁻¹))
    (hz : LogPair z₂ z₃ (c * (a + b * t) * (a * (c + d * t))⁻¹)) :
    HasDerivAt (fun x => Real.log (-(b * x * a⁻¹)) * Real.log (a + b * x) * Real.log (c + d * x) +
      -(2⁻¹ * (Real.log (-(b * x * a⁻¹)) + -Real.log (-(d * x * c⁻¹))) *
        (Real.log (a + b * x) + Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹)) ^ 2) +
      2⁻¹ * (Real.log (-(b * x * a⁻¹)) + -Real.log (-(b * c + -(a * d)) * x * (a * (c + d * x))⁻¹) +
        Real.log ((b * c + -(a * d)) * (b * (c + d * x))⁻¹)) * Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹) ^ 2 +
      (Real.log (c + d * x) + -Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹)) * u₂ (1 + b * x * a⁻¹) +
      (Real.log (a + b * x) + Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹)) * v₂ (1 + d * x * c⁻¹) +
      -(Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹) * w₂ (d * (a + b * x) * (b * (c + d * x))⁻¹)) +
      Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹) * z₂ (c * (a + b * x) * (a * (c + d * x))⁻¹) +
      -u₃ (1 + b * x * a⁻¹) + -v₃ (1 + d * x * c⁻¹) + -w₃ (d * (a + b * x) * (b * (c + d * x))⁻¹) +
      z₃ (c * (a + b * x) * (a * (c + d * x))⁻¹))
      (Real.log (a + b * t) * Real.log (c + d * t) * t⁻¹) t := by
  have ra := logDeriv_linear hA
  have rc := logDeriv_linear hC
  have rx : HasDerivAt (fun x : ℝ => x) (t * t⁻¹) t := (hasDerivAt_id' t).congr_deriv (mul_inv_cancel₀ ht).symm
  have ru : HasDerivAt (fun x => 1 + b * x * a⁻¹) ((1 + b * t * a⁻¹) * (b * (a + b * t)⁻¹)) t :=
    ((((hasDerivAt_id' t).const_mul b).mul_const a⁻¹).const_add 1).congr_deriv (by field_simp)
  have rv : HasDerivAt (fun x => 1 + d * x * c⁻¹) ((1 + d * t * c⁻¹) * (d * (c + d * t)⁻¹)) t :=
    ((((hasDerivAt_id' t).const_mul d).mul_const c⁻¹).const_add 1).congr_deriv (by field_simp)
  have hbC := mul_ne_zero hb hC
  have haC := mul_ne_zero ha hC
  have hcA := mul_ne_zero hc hA
  have rw' := logDeriv_mul (logDeriv_const_mul d ra) (logDeriv_inv (logDeriv_const_mul b rc) hbC)
  have rz := logDeriv_mul (logDeriv_const_mul c ra) (logDeriv_inv (logDeriv_const_mul a rc) haC)
  have rl := logDeriv_mul (logDeriv_const_mul a rc) (logDeriv_inv (logDeriv_const_mul c ra) hcA)
  have r1 : HasDerivAt (fun x => -(b * x * a⁻¹)) (-(b * t * a⁻¹) * t⁻¹) t :=
    (((hasDerivAt_id' t).const_mul b).mul_const a⁻¹).fun_neg.congr_deriv (by field_simp)
  have r2 : HasDerivAt (fun x => -(d * x * c⁻¹)) (-(d * t * c⁻¹) * t⁻¹) t :=
    (((hasDerivAt_id' t).const_mul d).mul_const c⁻¹).fun_neg.congr_deriv (by field_simp)
  have r3 := logDeriv_const_mul (b * c + -(a * d)) (logDeriv_inv (logDeriv_const_mul b rc) hbC)
  have r4 := logDeriv_mul (logDeriv_const_mul (-(b * c + -(a * d))) rx) (logDeriv_inv (logDeriv_const_mul a rc) haC)
  have n1 : -(b * t * a⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hb ht) (inv_ne_zero ha))
  have n2 : -(d * t * c⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hd ht) (inv_ne_zero hc))
  have la := deriv_log_of_logDeriv ra hA
  have lc := deriv_log_of_logDeriv rc hC
  have ll := deriv_log_of_logDeriv rl (mul_ne_zero (mul_ne_zero ha hC) (inv_ne_zero hcA))
  have l1 := deriv_log_of_logDeriv r1 n1
  have l2 := deriv_log_of_logDeriv r2 n2
  have l3 := deriv_log_of_logDeriv r3 (mul_ne_zero hD (inv_ne_zero hbC))
  have l4 := deriv_log_of_logDeriv r4 (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) ht) (inv_ne_zero haC))
  have hu := hu.comp (f := fun x => 1 + b * x * a⁻¹) (by
    rw [show 1 + b * t * a⁻¹ = (a + b * t) * a⁻¹ by field_simp]; exact mul_ne_zero hA (inv_ne_zero ha)) ru
  have hv := hv.comp (f := fun x => 1 + d * x * c⁻¹) (by
    rw [show 1 + d * t * c⁻¹ = (c + d * t) * c⁻¹ by field_simp]; exact mul_ne_zero hC (inv_ne_zero hc)) rv
  have hw := hw.comp (f := fun x => d * (a + b * x) * (b * (c + d * x))⁻¹)
    (mul_ne_zero (mul_ne_zero hd hA) (inv_ne_zero hbC)) rw'
  have hz := hz.comp (f := fun x => c * (a + b * x) * (a * (c + d * x))⁻¹)
    (mul_ne_zero hcA (inv_ne_zero haC)) rz
  have e1 : 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) := by ring
  have e2 : 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) := by ring
  have e3 : 1 + -(d * (a + b * t) * (b * (c + d * t))⁻¹) = (b * c + -(a * d)) * (b * (c + d * t))⁻¹ := by
    linear_combination -(mul_inv_cancel₀ hbC)
  have e4 : 1 + -(c * (a + b * t) * (a * (c + d * t))⁻¹) = -(b * c + -(a * d)) * t * (a * (c + d * t))⁻¹ := by
    linear_combination -(mul_inv_cancel₀ haC)
  beta_reduce at hu hv hw hz
  rw [e1] at hu
  rw [e2] at hv
  rw [e3] at hw
  rw [e4] at hz
  have r := (l1.fun_mul la).fun_mul lc
  have r := r.fun_add (((((l1.fun_add l2.fun_neg).const_mul (2⁻¹ : ℝ)).fun_mul ((la.fun_add ll).fun_pow 2)).fun_neg))
  have r := r.fun_add (((((l1.fun_add l4.fun_neg).fun_add l3).const_mul (2⁻¹ : ℝ)).fun_mul (ll.fun_pow 2)))
  have r := r.fun_add (((lc.fun_add ll.fun_neg).fun_mul hu.1))
  have r := r.fun_add (((la.fun_add ll).fun_mul hv.1))
  have r := r.fun_add ((ll.fun_mul hw.1).fun_neg)
  have r := r.fun_add ((ll.fun_mul hz.1))
  have r := r.fun_add (hu.2.fun_neg)
  have r := r.fun_add (hv.2.fun_neg)
  have r := r.fun_add (hw.2.fun_neg)
  have r := r.fun_add (hz.2)
  refine r.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  ring

/-- The four arguments of the polylogarithms, and what is left of 1. -/
theorem product_args {a b c d x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hA : 0 < a + b * x) (hC : 0 < c + d * x) :
    1 + b * x * a⁻¹ = a * ((a + b * x) * (a ^ 2)⁻¹) ∧ 1 + d * x * c⁻¹ = c * ((c + d * x) * (c ^ 2)⁻¹) ∧
      d * (a + b * x) * (b * (c + d * x))⁻¹ = b * d * ((a + b * x) * (b ^ 2 * (c + d * x))⁻¹) ∧
      c * (a + b * x) * (a * (c + d * x))⁻¹ = a * c * ((a + b * x) * (a ^ 2 * (c + d * x))⁻¹) ∧
      1 + -(d * (a + b * x) * (b * (c + d * x))⁻¹) = (b * c + -(a * d)) * (b * (c + d * x))⁻¹ ∧
      1 + -(c * (a + b * x) * (a * (c + d * x))⁻¹) = -(b * c + -(a * d)) * x * (a * (c + d * x))⁻¹ := by
  have hA := hA.ne'
  have hC := hC.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  · linear_combination -(mul_inv_cancel₀ (mul_ne_zero hb hC))
  · linear_combination -(mul_inv_cancel₀ (mul_ne_zero ha hC))

/-- RUBI 3.3 #41 over ℝ, where `a`, `c`, and `b d` are positive. -/
theorem rule51_real_form_v2fractional_real : rule51_real_form.HoldsFX rule51_real_form.heads .real :=
  ⟨by simp [Supported, rule51_real_form.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerCalc.realWith E
    have pl := PolyLogCalc.real (Ext.Admits.single hE (by simp [rule51_real_form.heads]))
    have hlt : ∀ x y, (Interp.real.withExt E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (Interp.real.withExt E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (Interp.real.withExt E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (Interp.real.withExt E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((Interp.real.withExt E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((Interp.real.withExt E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((Interp.real.withExt E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (Interp.real.withExt E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExt.realWith E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rule51_real_form, CondF, DefinedF, evalF, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc, hbd⟩ := hcs
    have hac := mul_pos ha hc
    have a0 := ha.ne'
    have c0 := hc.ne'
    have b0 := left_ne_zero_of_mul hbd.ne'
    have d0 := right_ne_zero_of_mul hbd.ne'
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExt.realWith E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 0 < 1 + b * v * a⁻¹ ∧ 0 < 1 + d * v * c⁻¹ ∧ 0 < d * (a + b * v) * (b * (c + d * v))⁻¹ ∧ 0 < c * (a + b * v) * (a * (c + d * v))⁻¹ ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_of_closed_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := product_args a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_pos ha p1, mul_pos hc p2, mul_pos hbd p3, mul_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou : 1 + -(1 + b * v * a⁻¹) < 1 := by linarith
      have iu := one_sub_inv_lt qu
      have nu : 1 + -(1 + b * v * a⁻¹) ≠ 0 := fun h => m1 (by linarith)
      have ov : 1 + -(1 + d * v * c⁻¹) < 1 := by linarith
      have iv := one_sub_inv_lt qv
      have nv : 1 + -(1 + d * v * c⁻¹) ≠ 0 := fun h => m2 (by linarith)
      have ow : 1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) < 1 := by linarith
      have iw := one_sub_inv_lt qw
      have oz : 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) < 1 := by linarith
      have iz := one_sub_inv_lt qz
      simp only [rule51_real_form, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, pl.dom, absDefined_real, lnDefined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, qu, iu, nu, qu.ne', ov, qv, iv, nv, qv.ne', ow, qw, iw, nw, qw.ne', oz, qz, iz, nz, qz.ne']
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := product_deriv a0 b0 c0 d0 hD v0 A0 C0
        (reflectedPair qu nu) (reflectedPair qv nv) (reflectedPair qw nw) (reflectedPair qz nz)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rule51_real_form, evalF, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rule51_real_form, evalF, evalArgsF, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

/-- RUBI 3.3 #41 over ℝ, where `a` and `c` are positive and `b d` is negative. -/
theorem rule51_real_form_opposite_v2fractional_real : rule51_real_form_opposite.HoldsFX rule51_real_form_opposite.heads .real :=
  ⟨by simp [Supported, rule51_real_form_opposite.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerCalc.realWith E
    have pl := PolyLogCalc.real (Ext.Admits.single hE (by simp [rule51_real_form_opposite.heads]))
    have hlt : ∀ x y, (Interp.real.withExt E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (Interp.real.withExt E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (Interp.real.withExt E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (Interp.real.withExt E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((Interp.real.withExt E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((Interp.real.withExt E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((Interp.real.withExt E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (Interp.real.withExt E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExt.realWith E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rule51_real_form_opposite, CondF, DefinedF, evalF, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc, hbd⟩ := hcs
    have hac := mul_pos ha hc
    have a0 := ha.ne'
    have c0 := hc.ne'
    have b0 := left_ne_zero_of_mul hbd.ne
    have d0 := right_ne_zero_of_mul hbd.ne
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExt.realWith E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 0 < 1 + b * v * a⁻¹ ∧ 0 < 1 + d * v * c⁻¹ ∧ d * (a + b * v) * (b * (c + d * v))⁻¹ < 0 ∧ 0 < c * (a + b * v) * (a * (c + d * v))⁻¹ ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_of_closed_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := product_args a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_pos ha p1, mul_pos hc p2, mul_neg_of_neg_of_pos hbd p3, mul_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou : 1 + -(1 + b * v * a⁻¹) < 1 := by linarith
      have iu := one_sub_inv_lt qu
      have nu : 1 + -(1 + b * v * a⁻¹) ≠ 0 := fun h => m1 (by linarith)
      have ov : 1 + -(1 + d * v * c⁻¹) < 1 := by linarith
      have iv := one_sub_inv_lt qv
      have nv : 1 + -(1 + d * v * c⁻¹) ≠ 0 := fun h => m2 (by linarith)
      have ow := qw.trans one_pos
      have oz : 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) < 1 := by linarith
      have iz := one_sub_inv_lt qz
      simp only [rule51_real_form_opposite, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, pl.dom, absDefined_real, lnDefined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, qu, iu, nu, qu.ne', ov, qv, iv, nv, qv.ne', ow, oz, qz, iz, nz, qz.ne']
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := product_deriv a0 b0 c0 d0 hD v0 A0 C0
        (reflectedPair qu nu) (reflectedPair qv nv) (polyLogPair (qw.trans one_pos) qw.ne) (reflectedPair qz nz)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rule51_real_form_opposite, evalF, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rule51_real_form_opposite, evalF, evalArgsF, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

/-- RUBI 3.3 #41 over ℝ, where `a` and `b d` are positive and `c` is negative. -/
theorem rule51_real_form_mixed_v2fractional_real : rule51_real_form_mixed.HoldsFX rule51_real_form_mixed.heads .real :=
  ⟨by simp [Supported, rule51_real_form_mixed.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerCalc.realWith E
    have pl := PolyLogCalc.real (Ext.Admits.single hE (by simp [rule51_real_form_mixed.heads]))
    have hlt : ∀ x y, (Interp.real.withExt E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (Interp.real.withExt E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (Interp.real.withExt E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (Interp.real.withExt E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((Interp.real.withExt E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((Interp.real.withExt E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((Interp.real.withExt E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (Interp.real.withExt E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExt.realWith E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rule51_real_form_mixed, CondF, DefinedF, evalF, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc, hbd⟩ := hcs
    have hac := mul_neg_of_pos_of_neg ha hc
    have a0 := ha.ne'
    have c0 := hc.ne
    have b0 := left_ne_zero_of_mul hbd.ne'
    have d0 := right_ne_zero_of_mul hbd.ne'
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExt.realWith E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 0 < 1 + b * v * a⁻¹ ∧ 1 + d * v * c⁻¹ < 0 ∧ 0 < d * (a + b * v) * (b * (c + d * v))⁻¹ ∧ c * (a + b * v) * (a * (c + d * v))⁻¹ < 0 ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_of_closed_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := product_args a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_pos ha p1, mul_neg_of_neg_of_pos hc p2, mul_pos hbd p3, mul_neg_of_neg_of_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou : 1 + -(1 + b * v * a⁻¹) < 1 := by linarith
      have iu := one_sub_inv_lt qu
      have nu : 1 + -(1 + b * v * a⁻¹) ≠ 0 := fun h => m1 (by linarith)
      have ov := qv.trans one_pos
      have ow : 1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) < 1 := by linarith
      have iw := one_sub_inv_lt qw
      have oz := qz.trans one_pos
      simp only [rule51_real_form_mixed, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, pl.dom, absDefined_real, lnDefined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, qu, iu, nu, qu.ne', ov, ow, qw, iw, nw, qw.ne', oz]
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := product_deriv a0 b0 c0 d0 hD v0 A0 C0
        (reflectedPair qu nu) (polyLogPair (qv.trans one_pos) qv.ne) (reflectedPair qw nw) (polyLogPair (qz.trans one_pos) qz.ne)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rule51_real_form_mixed, evalF, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rule51_real_form_mixed, evalF, evalArgsF, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

/-- RUBI 3.3 #41 over ℝ, where `a` is positive and `c` and `b d` are negative. -/
theorem rule51_real_form_mixed_opposite_v2fractional_real : rule51_real_form_mixed_opposite.HoldsFX rule51_real_form_mixed_opposite.heads .real :=
  ⟨by simp [Supported, rule51_real_form_mixed_opposite.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerCalc.realWith E
    have pl := PolyLogCalc.real (Ext.Admits.single hE (by simp [rule51_real_form_mixed_opposite.heads]))
    have hlt : ∀ x y, (Interp.real.withExt E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (Interp.real.withExt E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (Interp.real.withExt E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (Interp.real.withExt E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((Interp.real.withExt E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((Interp.real.withExt E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((Interp.real.withExt E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (Interp.real.withExt E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExt.realWith E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rule51_real_form_mixed_opposite, CondF, DefinedF, evalF, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc, hbd⟩ := hcs
    have hac := mul_neg_of_pos_of_neg ha hc
    have a0 := ha.ne'
    have c0 := hc.ne
    have b0 := left_ne_zero_of_mul hbd.ne
    have d0 := right_ne_zero_of_mul hbd.ne
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExt.realWith E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 0 < 1 + b * v * a⁻¹ ∧ 1 + d * v * c⁻¹ < 0 ∧ d * (a + b * v) * (b * (c + d * v))⁻¹ < 0 ∧ c * (a + b * v) * (a * (c + d * v))⁻¹ < 0 ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_of_closed_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := product_args a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_pos ha p1, mul_neg_of_neg_of_pos hc p2, mul_neg_of_neg_of_pos hbd p3, mul_neg_of_neg_of_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou : 1 + -(1 + b * v * a⁻¹) < 1 := by linarith
      have iu := one_sub_inv_lt qu
      have nu : 1 + -(1 + b * v * a⁻¹) ≠ 0 := fun h => m1 (by linarith)
      have ov := qv.trans one_pos
      have ow := qw.trans one_pos
      have oz := qz.trans one_pos
      simp only [rule51_real_form_mixed_opposite, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, pl.dom, absDefined_real, lnDefined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, qu, iu, nu, qu.ne', ov, ow, oz]
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := product_deriv a0 b0 c0 d0 hD v0 A0 C0
        (reflectedPair qu nu) (polyLogPair (qv.trans one_pos) qv.ne) (polyLogPair (qw.trans one_pos) qw.ne) (polyLogPair (qz.trans one_pos) qz.ne)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rule51_real_form_mixed_opposite, evalF, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rule51_real_form_mixed_opposite, evalF, evalArgsF, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

/-- RUBI 3.3 #41 over ℝ, where `a` and `c` are negative. -/
theorem rule51_real_form_negative_v2fractional_real : rule51_real_form_negative.HoldsFX rule51_real_form_negative.heads .real :=
  ⟨by simp [Supported, rule51_real_form_negative.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerCalc.realWith E
    have pl := PolyLogCalc.real (Ext.Admits.single hE (by simp [rule51_real_form_negative.heads]))
    have hlt : ∀ x y, (Interp.real.withExt E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (Interp.real.withExt E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (Interp.real.withExt E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (Interp.real.withExt E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((Interp.real.withExt E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((Interp.real.withExt E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (Interp.real.withExt E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExt.realWith E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((Interp.real.withExt E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (Interp.real.withExt E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExt.realWith E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rule51_real_form_negative, CondF, DefinedF, evalF, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc⟩ := hcs
    have hbd : 0 < b * d := by
      obtain ⟨⟨h1, h2⟩, -⟩ := hF.self_of_nhds
      have h4 : 0 < (b * t) * (d * t) := mul_pos (by linarith) (by linarith)
      have h5 : 0 < b * d * t ^ 2 := by linarith
      exact pos_of_mul_pos_left h5 (sq_nonneg t)
    have hac := mul_pos_of_neg_of_neg ha hc
    have a0 := ha.ne
    have c0 := hc.ne
    have b0 := left_ne_zero_of_mul hbd.ne'
    have d0 := right_ne_zero_of_mul hbd.ne'
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExt.realWith E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 1 + b * v * a⁻¹ < 0 ∧ 1 + d * v * c⁻¹ < 0 ∧ 0 < d * (a + b * v) * (b * (c + d * v))⁻¹ ∧ 0 < c * (a + b * v) * (a * (c + d * v))⁻¹ ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_of_closed_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := product_args a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_neg_of_neg_of_pos ha p1, mul_neg_of_neg_of_pos hc p2, mul_pos hbd p3, mul_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou := qu.trans one_pos
      have ov := qv.trans one_pos
      have ow : 1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) < 1 := by linarith
      have iw := one_sub_inv_lt qw
      have oz : 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) < 1 := by linarith
      have iz := one_sub_inv_lt qz
      simp only [rule51_real_form_negative, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, pl.dom, absDefined_real, lnDefined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, ov, ow, qw, iw, nw, qw.ne', oz, qz, iz, nz, qz.ne']
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := product_deriv a0 b0 c0 d0 hD v0 A0 C0
        (polyLogPair (qu.trans one_pos) qu.ne) (polyLogPair (qv.trans one_pos) qv.ne) (reflectedPair qw nw) (reflectedPair qz nz)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rule51_real_form_negative, evalF, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rule51_real_form_negative, evalF, evalArgsF, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

end OSR.Rubi.S3_3
