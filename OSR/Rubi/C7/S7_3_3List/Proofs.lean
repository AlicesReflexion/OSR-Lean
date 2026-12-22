module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_3List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements
public import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_3List

section
open Calculus

def listRule56 : CRule := { Toolkit.rubi736r56 with
  conditions := [(.eq (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_z
    1))) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1))))), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.or (.or (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "p")) (.eq (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v
    "n") (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))) (.eq (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_z 1)))) (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z
    (-5)))), (.or (.or (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "p")) (.eq (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))) (.eq (Toolkit.Statements.Helpers.integrationBounds_v "p")
    (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_z 1)))) (.gt (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "m"))), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "p"))),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)] }

def listRule56_exponential : CRule := { Toolkit.rubi733er56 with
  conditions := [(.eq (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_z
    1))) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1))))), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.or (.or (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "p")) (.eq (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v
    "n") (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))) (.eq (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_z 1)))) (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z
    (-5)))), (.or (.or (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "p")) (.eq (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))) (.eq (Toolkit.Statements.Helpers.integrationBounds_v "p")
    (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_z 1)))) (.gt (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "m"))), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "p"))),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.iv5 _root_.OSR.Toolkit.iv6 _root_.OSR.Toolkit.iv7 _root_.OSR.Toolkit.iv8 _root_.OSR.Toolkit.iv9 _root_.OSR.Toolkit.iv10 _root_.OSR.Toolkit.iv11 _root_.OSR.Toolkit.iv12 _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.3.3 #4: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem listRule4_exponent_fractional_real : listRule4_exponent.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule4_exponent.conditions
    listRule4_exponent.body listRule4_exponent.result
      listRule4_exponent.integrals
  intro env hcs t hF
  simp [listRule4_exponent, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨h1, hu⟩ := hF
  have hp := hu.mono fun x h => S7_3.pos_of h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.1⟩, hp.mono fun x h => Or.inl h.2,
    hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ?_⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  rw [S7_3.exp_artanh n s r]
  ring

/-- 7.3.3 #52: `exp (n artanh (1/(a x))) (c + d x)^(n/2)` with `d = -a c`. -/
theorem listRule52_fractional_real : listRule52.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x"
    listRule52.conditions
    listRule52.body listRule52.result
  intro env hcs t hF
  simp [listRule52, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, hpn, hn⟩ := hcs
  have hw := S7_3.ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have p1 : p + 1 ≠ 0 := by
    intro h0
    refine S7_3.not_int hn (-1) ?_
    push_cast
    linarith
  have hq := Toolkit.inv_sq hw hu.self_of_nhds
  have b0 : c + d * t ≠ 0 := K.ne_zero _ _ h1.self_of_nhds
  refine ⟨⟨⟨h1, h2, hu⟩, Or.inl ⟨a0, p1⟩⟩, ?_⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => c + d * v) h1.self_of_nhds
    (((hasDerivAt_id' t).const_mul d).const_add c)
  simp only [Toolkit.real_pow_eq] at e1
  refine (((((((hasDerivAt_id' t).const_mul a).const_add 1).fun_mul e1).fun_mul
    (S7_3.exp_inv_d n hw hu.self_of_nhds))).mul_const _).congr_deriv ?_
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  generalize (c + d * t) ^ p = W
  have hd : d = -(a * c) := by linarith
  have hn2 : n = 2 * p := by linarith
  subst hd hn2
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at b0
  have q1 : a * t - 1 ≠ 0 := by
    intro h
    apply b0
    linear_combination -c * h
  have q2 : a * t + 1 ≠ 0 := by
    intro h
    have : (a * t) ^ 2 - 1 = 0 := by linear_combination (a * t - 1) * h
    exact hq.ne' this
  have q3 : (a * t) ^ 2 - 1 = (a * t - 1) * (a * t + 1) := by ring
  have q4 : c + -(a * c) * t = -c * (a * t - 1) := by ring
  rw [q3, q4]
  field_simp
  ring

/-- 7.3.3 #2: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem listRule2_exponent_fractional_real : listRule2_exponent.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule2_exponent.conditions
    listRule2_exponent.body listRule2_exponent.result
      listRule2_exponent.integrals
  intro env hcs t hF
  simp [listRule2_exponent, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨h1, hu⟩ := hF
  have hp := hu.mono fun x h => S7_3.pos_of h
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(a ^ 2 * x ^ 2) :=
    hp.mono fun x h => by
      rw [S7_3.sq_fac]
      exact mul_pos h.1 h.2
  have two : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.1⟩, ⟨hp.mono fun x h => Or.inl h.2,
    hq.mono fun x h => ⟨two, h.le⟩⟩, ?_⟩, fun Φ h => ?_⟩
  · filter_upwards [hp, hq] with x h h'
    exact Or.inl ⟨(Real.rpow_pos_of_pos h.2 _).ne', (Real.sqrt_pos.2 h').ne'⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  change _ * (_ * Real.sqrt _)⁻¹ = _
  have e1 : (n + 1) * 2⁻¹ = n * 2⁻¹ + 1 / 2 := by ring
  have e2 : n * 2⁻¹ = (n + -1) * 2⁻¹ + 1 / 2 := by ring
  rw [S7_3.exp_artanh n s r, S7_3.sq_fac, Real.sqrt_mul s.le, e1, Real.rpow_add s, ← Real.sqrt_eq_rpow]
  have e3 : (1 + -(a * t)) ^ (n * 2⁻¹) =
      (1 + -(a * t)) ^ ((n + -1) * 2⁻¹) * Real.sqrt (1 + -(a * t)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add r, ← e2]
  rw [e3]
  have s1 := (Real.sqrt_pos.2 s).ne'
  have r1 := (Real.sqrt_pos.2 r).ne'
  have r2 := (Real.rpow_pos_of_pos r ((n + -1) * 2⁻¹)).ne'
  generalize (1 + -(a * t)) ^ ((n + -1) * 2⁻¹) = A at *
  generalize (1 + a * t) ^ (n * 2⁻¹) = B at *
  generalize Real.sqrt (1 + a * t) = C at *
  generalize Real.sqrt (1 + -(a * t)) = D at *
  field_simp

/-- 7.3.3 #53: `c + d x` is `d x (1 + c/(d x))`, with `p` an integer. -/
theorem listRule53_fractional_real : listRule53.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule53.conditions
    listRule53.body listRule53.result
      listRule53.integrals
  intro env hcs t hF
  simp [listRule53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, -, k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have hw := h2.mono fun x h => S7_3.ne_of_inv h
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hb : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 := h1.mono fun x h => K.ne_zero _ _ h
  have d0 : d ≠ 0 := by
    rintro rfl
    have h : a ^ 2 * c ^ 2 = 0 := by linarith
    have hc : c = 0 := by simpa [a0] using h
    exact hb.self_of_nhds (by rw [hc]; ring)
  have e0 : ∀ x, x ≠ 0 → c + d * x = d * (x * (1 + c * (d * x)⁻¹)) := by
    intro x h
    field_simp
    ring
  refine ⟨⟨⟨hx.mono fun x h => Or.inr ⟨h, k, rfl⟩, hx.mono fun x h => Or.inl ⟨d0, h⟩, ?_⟩,
    h2, hu⟩, fun Φ h => ⟨Or.inr ⟨d0, k, rfl⟩, ?_⟩⟩
  · filter_upwards [hx, hb] with x h h'
    rw [e0 x h] at h'
    exact Or.inr ⟨right_ne_zero_of_mul (right_ne_zero_of_mul h'), k, rfl⟩
  refine (h.const_mul _).congr_deriv ?_
  rw [e0 t hx.self_of_nhds]
  simp only [Real.rpow_intCast, mul_zpow]
  ring

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem listRule50_fractional_real : CRule.HoldsF listRule50 .real :=
  antiderivSubstHoldsF_const (by decide) fun env hc => by
    have hn := RealRule.int (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hm := RealRule.not_int (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have ha : env "a" ≠ 0 := value_ne_zero (e := .var "a") (hc _ (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨-1, fun v => v⁻¹, fun v hF => ?_⟩
    dsimp only [listRule50] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals, Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hF
    have hv := RealRule.pos_of_not_int hm h₁
    have e : v⁻¹ * (env "a")⁻¹ = (env "a" * v)⁻¹ := by rw [mul_inv, mul_comm]
    have e₁ : -1 * v⁻¹ * (env "a")⁻¹ = -(env "a" * v)⁻¹ := by rw [← e]; ring
    have e₂ : 1 + -1 * v⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ =
        (1 + (env "a" * v)⁻¹) * (1 - (env "a" * v)⁻¹) := by rw [← e]; ring
    simp only [e, e₁, e₂, RealRule.exp_artanh h₃ h₄, RealRule.inv_rpow_add_two hv]
    generalize (env "a" * v)⁻¹ = w at h₃ h₄ ⊢
    have p₁ : 0 < 1 + w := by linarith
    have p₂ : 0 < 1 - w := by linarith
    have hy : 0 < v⁻¹ := inv_pos.2 hv
    have q₁ := Real.rpow_pos_of_pos hv (env "m")
    rw [← sub_eq_add_neg, show (env "n" + 1) * 2⁻¹ = env "n" * 2⁻¹ + 1 / 2 by ring,
      show (env "n" + -1) * 2⁻¹ = env "n" * 2⁻¹ - 1 / 2 by ring, Real.rpow_add p₁, Real.rpow_sub p₂,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul p₁.le]
    have q₂ := Real.rpow_pos_of_pos p₂ (env "n" * 2⁻¹)
    have q₃ := Real.sqrt_pos.2 p₁
    have q₄ := Real.sqrt_pos.2 p₂
    refine ⟨hv.ne', fun E hE hx => ?_, ⟨⟨ha, .inl p₁⟩, ⟨⟨.inl hy, ha, .inl p₂⟩, pow_ne_zero 2 ha, by positivity⟩,
      by positivity⟩, _, RealRule.hasStrictDerivAt_inv hv.ne', by simp [hv.ne'], ?_⟩
    · rw [hx, mul_assoc, RealRule.rpow_mul_inv_rpow hv]
      exact ⟨⟨.inl hv, hv.ne', .inl hy⟩, mul_one _⟩
    · field_simp

theorem listRule51_fractional_real : CRule.HoldsF listRule51 .real :=
  antiderivSubstHoldsF_const (by decide) fun env hc => by
    have hm := RealRule.not_int (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have ha : env "a" ≠ 0 := value_ne_zero (e := .var "a") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    refine ⟨-1, fun v => v⁻¹, fun v hF => ?_⟩
    dsimp only [listRule51] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals, Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hF
    have hv := RealRule.pos_of_not_int hm h₁
    have e : v⁻¹ * (env "a")⁻¹ = (env "a" * v)⁻¹ := by rw [mul_inv, mul_comm]
    have e₁ : -1 * v⁻¹ * (env "a")⁻¹ = -(env "a" * v)⁻¹ := by rw [← e]; ring
    simp only [e, e₁, RealRule.exp_artanh h₃ h₄, RealRule.inv_rpow_add_two hv]
    generalize (env "a" * v)⁻¹ = w at h₃ h₄ ⊢
    have p₁ : 0 < 1 + w := by linarith
    have p₂ : 0 < 1 - w := by linarith
    have hy : 0 < v⁻¹ := inv_pos.2 hv
    have q₁ := Real.rpow_pos_of_pos hv (env "m")
    have q₂ := Real.rpow_pos_of_pos p₂ (env "n" * 2⁻¹)
    rw [← sub_eq_add_neg]
    refine ⟨hv.ne', fun E hE hx => ?_, ⟨⟨ha, .inl p₁⟩, ⟨.inl hy, ha, .inl p₂⟩, by positivity⟩, _,
      RealRule.hasStrictDerivAt_inv hv.ne', by simp [hv.ne'], ?_⟩
    · rw [hx, mul_assoc, RealRule.rpow_mul_inv_rpow hv]
      exact ⟨⟨.inl hv, hv.ne', .inl hy⟩, mul_one _⟩
    · field_simp

end

end OSR.Rubi.S7_3_3List
