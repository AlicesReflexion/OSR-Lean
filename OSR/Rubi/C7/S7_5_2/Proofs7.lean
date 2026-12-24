module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_2.Proofs1
public import OSR.Rubi.C7.S7_5_2.Proofs2
public import OSR.Rubi.C7.S7_5_2.Stated
public import OSR.Toolkit.ExponentialInverseHyperbolic
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: the exponential of the inverse hyperbolic secant and cosecant

The integrand is rewritten with `exp(arccosh(1/w)) = (1 + √(1 - w) √(1 + w))/w` or
`exp(arcsinh(1/w)) = 1/w + √(1 + 1/w²)`. -/

namespace OSR.Rubi.S7_5_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}


theorem rule23_rewrite (L : Laws I P) (ic : InvCalc I) (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule23] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨k, hk⟩ := hc
  obtain ⟨u0, hf⟩ := ht
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have e := X.arcsinh _ hf
  rw [inv_pow] at r1 r2 e
  have n := X.ne (I.fn .arcsinh (env "u")⁻¹)
  have n1 := L.pow.int_defined _ k n
  have n2 := pow_ne_zero 2 u0
  simp only [one_mul]
  rw [← e, hk, X.int, ← L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · ring
  all_goals tauto

theorem rule28_rewrite (L : Laws I P) (ic : InvCalc I) (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule28] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨k, hk⟩ := hc
  obtain ⟨hm, u0, hf⟩ := ht
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have e := X.arcsinh _ hf
  rw [inv_pow] at r1 r2 e
  have n := X.ne (I.fn .arcsinh (env "u")⁻¹)
  have n1 := L.pow.int_defined _ k n
  have n2 := pow_ne_zero 2 u0
  simp only [one_mul]
  rw [← e, hk, X.int, ← L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · ring
  all_goals tauto

theorem rule22_rewrite (L : Laws I P) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (X : ExpInverse I) (hz : ∀ u, I.fnDefined .arccosh u → -1 + u ≠ 0) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule22] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨k, hk⟩ := hc
  obtain ⟨u0, hf⟩ := ht
  have h := hc'.sechAt R S u0 hf (hz _ hf)
  obtain ⟨r1, r2⟩ := X.ratio _ h.minus h.plus
  have r3 := r1.1
  have e := X.sech h u0 hf
  have n := X.ne (I.fn .arccosh (env "u")⁻¹)
  have n1 := L.pow.int_defined _ k n
  have n2 := h.plus.2
  have e2 : (env "u")⁻¹ + I.root ((1 + -env "u") * (1 + env "u")⁻¹) 2 +
      (env "u")⁻¹ * I.root ((1 + -env "u") * (1 + env "u")⁻¹) 2 = I.exp (I.fn .arccosh (env "u")⁻¹) := by
    have q0 := R.ne _ h.plus
    have q2 := R.sq _ h.plus
    rw [e, r2]
    generalize I.root (1 + -env "u") 2 = p at *
    generalize I.root (1 + env "u") 2 = q at *
    field_simp
    linear_combination -p * q2
  simp only [one_mul, neg_one_mul]
  rw [e2, hk, X.int, ← L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · ring
  all_goals tauto

theorem rule27_rewrite (L : Laws I P) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (X : ExpInverse I) (hz : ∀ u, I.fnDefined .arccosh u → -1 + u ≠ 0) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule27] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨k, hk⟩ := hc
  obtain ⟨hm, u0, hf⟩ := ht
  have h := hc'.sechAt R S u0 hf (hz _ hf)
  obtain ⟨r1, r2⟩ := X.ratio _ h.minus h.plus
  have r3 := r1.1
  have e := X.sech h u0 hf
  have n := X.ne (I.fn .arccosh (env "u")⁻¹)
  have n1 := L.pow.int_defined _ k n
  have n2 := h.plus.2
  have e2 : (env "u")⁻¹ + I.root ((1 + -env "u") * (1 + env "u")⁻¹) 2 +
      (env "u")⁻¹ * I.root ((1 + -env "u") * (1 + env "u")⁻¹) 2 = I.exp (I.fn .arccosh (env "u")⁻¹) := by
    have q0 := R.ne _ h.plus
    have q2 := R.sq _ h.plus
    rw [e, r2]
    generalize I.root (1 + -env "u") 2 = p at *
    generalize I.root (1 + env "u") 2 = q at *
    field_simp
    linear_combination -p * q2
  simp only [one_mul, neg_one_mul]
  rw [e2, hk, X.int, ← L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · ring
  all_goals tauto

theorem rule21_rewrite [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule21] at ht ⊢
  read_rule at ht ⊢
  have hp : P.powDefined t (env "p") := by tauto
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have hf : I.fnDefined .arcsinh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  obtain ⟨i1, i2⟩ := L.alg.mul_int t (env "p") 2 hp
  rw [show env "p" * ((2 : ℤ) : 𝕜) = 2 * env "p" by push_cast; ring] at i1 i2
  have e1 : env "a" ^ 2 * P.pow t (2 * env "p") = (env "a" * P.pow t (env "p")) ^ 2 := by rw [i2, mul_pow]; norm_cast
  have e2 := X.arcsinh _ hf
  rw [inv_pow] at r1 r2 e2
  have s0 := pow_ne_zero 2 u0
  have s1 := s0
  rw [← e1] at s1
  simp only [one_mul, e1, e2]
  refine ⟨fun _ => 0, fun _ => (env "a")⁻¹, fun _ => 1, 0, fun v y z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · field_simp
    try ring
  all_goals tauto

theorem rule26_rewrite [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule26] at ht ⊢
  read_rule at ht ⊢
  have hp : P.powDefined t (env "p") := by tauto
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have hf : I.fnDefined .arcsinh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  have hm : P.powDefined t (env "m") := by tauto
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  obtain ⟨i1, i2⟩ := L.alg.mul_int t (env "p") 2 hp
  rw [show env "p" * ((2 : ℤ) : 𝕜) = 2 * env "p" by push_cast; ring] at i1 i2
  have e1 : env "a" ^ 2 * P.pow t (2 * env "p") = (env "a" * P.pow t (env "p")) ^ 2 := by rw [i2, mul_pow]; norm_cast
  have e2 := X.arcsinh _ hf
  rw [inv_pow] at r1 r2 e2
  obtain ⟨j1, j2⟩ := PowerAlg.combo L.pow L.alg 1 (-1) 0 (env "m" + -1 * env "p") hm hp (by push_cast; ring)
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one] at j2
  have s0 := pow_ne_zero 2 u0
  have s1 := s0
  rw [← e1] at s1
  simp only [one_mul, e1, e2, j2]
  refine ⟨fun _ => 0, fun _ => (env "a")⁻¹, fun _ => 1, 0, fun v y z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · field_simp
    try ring
  all_goals tauto

theorem rule30_rewrite [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule30] at hc ht ⊢
  read_rule at hc ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have q0 : env "a" + env "b" * t ^ 2 ≠ 0 := by tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have q1 : env "a" + env "b" * t ^ 2 = env "a" * (1 + (env "c" * t) ^ 2) := by linear_combination t ^ 2 * hc
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul (q1 ▸ q0)
  have q9 := mul_ne_zero t0 q0
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have e2 := X.arcsinh _ hf
  have r3 := ic.root_ne r1 r2
  have r4 := L.root_sq _ r1
  have e3 : (env "c" * t)⁻¹ ^ 2 = (env "c" ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow]
  rw [e3] at r1 r2 r3 r4 e2
  have s0 : env "c" ^ 2 * t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have s1 := pow_ne_zero 2 t0
  have s2 := mul_ne_zero s1 r3
  have s3 := mul_ne_zero a0 (pow_ne_zero 2 c0)
  have q2 : 1 + (env "c" * t) ^ 2 = (env "c" * t) ^ 2 * I.root (1 + (env "c" ^ 2 * t ^ 2)⁻¹) 2 ^ 2 := by
    rw [r4]
    field_simp
    try ring
  have q3 := q0
  rw [q1, q2] at q3
  refine ⟨fun _ => 0, fun _ => (env "a" * env "c" ^ 2)⁻¹, fun _ => (env "c")⁻¹, 0, fun v y z => by simp only [one_mul]; ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · simp only [one_mul, mul_one, e2, q1, q2]
    clear hF
    generalize I.root (1 + (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    field_simp
    try ring
  all_goals
    try simp only [one_mul, mul_one]
    tauto

theorem rule32_rewrite [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule32] at hc ht ⊢
  read_rule at hc ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have q0 : env "a" + env "b" * t ^ 2 ≠ 0 := by tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have q1 : env "a" + env "b" * t ^ 2 = env "a" * (1 + (env "c" * t) ^ 2) := by linear_combination t ^ 2 * hc
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul (q1 ▸ q0)
  have q9 := mul_ne_zero t0 q0
  have hm : P.powDefined (env "d" * t) (env "m") := by tauto
  have d0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)
  have j1 := L.pow.defined_of_eq (q := env "m" + -1) (-1) hm (by push_cast; ring)
  have j2 := L.pow.pow_eq (p := env "m") (q := env "m" + -1) (-1) (mul_ne_zero d0 t0) (by push_cast; ring)
  have j3 := L.pow.defined_of_eq (q := env "m" + -1 * 2) (-2) hm (by push_cast; ring)
  have j4 := L.pow.pow_eq (p := env "m") (q := env "m" + -1 * 2) (-2) (mul_ne_zero d0 t0) (by push_cast; ring)
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have e2 := X.arcsinh _ hf
  have r3 := ic.root_ne r1 r2
  have r4 := L.root_sq _ r1
  have e3 : (env "c" * t)⁻¹ ^ 2 = (env "c" ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow]
  rw [e3] at r1 r2 r3 r4 e2
  have s0 : env "c" ^ 2 * t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have s1 := pow_ne_zero 2 t0
  have s2 := mul_ne_zero s1 r3
  have s3 := mul_ne_zero a0 (pow_ne_zero 2 c0)
  have q2 : 1 + (env "c" * t) ^ 2 = (env "c" * t) ^ 2 * I.root (1 + (env "c" ^ 2 * t ^ 2)⁻¹) 2 ^ 2 := by
    rw [r4]
    field_simp
    try ring
  have q3 := q0
  rw [q1, q2] at q3
  refine ⟨fun _ => 0, fun _ => env "d" ^ 2 * (env "a" * env "c" ^ 2)⁻¹, fun _ => env "d" * (env "c")⁻¹, 0, fun v y z => by simp only [one_mul]; ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · simp only [one_mul, mul_one, e2, q1, q2, j2, j4]
    clear hF
    generalize I.root (1 + (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize P.pow (env "d" * t) (env "m") = Y
    field_simp
    try ring
  all_goals
    try simp only [one_mul, mul_one]
    tauto

theorem rule29_rewrite [CharZero 𝕜] (L : Laws I P) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I) (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule29] at hc ht ⊢
  read_rule at hc ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have q0 : env "a" + env "b" * t ^ 2 ≠ 0 := by tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have q1 : env "a" + env "b" * t ^ 2 = env "a" * (1 + -(env "c" * t) ^ 2) := by linear_combination t ^ 2 * hc
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul (q1 ▸ q0)
  have q9 := mul_ne_zero t0 q0
  have z0 : -1 + (env "c" * t)⁻¹ ≠ 0 := by
    intro h
    refine q0 ?_
    have h1 : (env "c" * t)⁻¹ = 1 := by linear_combination h
    rw [q1, inv_eq_one.1 h1]
    ring
  have h := hc'.sechAt R S u0 hf z0
  have e2 := X.sech h u0 hf
  obtain ⟨i1, i2⟩ := R.inv _ h.plus
  have i3 := i1.1
  have h2 := h.plus.2
  have m1 := h.minus.1
  have n1 := R.ne _ h.minus
  have n2 := R.ne _ h.plus
  have m2 := mul_ne_zero t0 n1
  have ac := mul_ne_zero a0 c0
  have r4 := R.sq _ h.minus
  have r5 := R.sq _ h.plus
  have e1 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  have q2 : 1 + -(env "c" * t) ^ 2 = I.root (1 + -(env "c" * t)) 2 ^ 2 * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [r4, r5]
    ring
  have q3 := q0
  rw [q1, q2] at q3
  refine ⟨fun _ => 0, fun _ => (env "a" * env "c")⁻¹, fun _ => (env "c")⁻¹, 0, fun v y z => by simp only [one_mul]; ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · simp only [one_mul, mul_one, e1, e2, i2, q1, q2]
    clear hF
    generalize I.root (1 + -(env "c" * t)) 2 = s at *
    generalize I.root (1 + env "c" * t) 2 = r at *
    field_simp
    try ring
  all_goals
    try simp only [one_mul, mul_one, e1]
    tauto

theorem rule31_rewrite [CharZero 𝕜] (L : Laws I P) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I) (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule31] at hc ht ⊢
  read_rule at hc ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have q0 : env "a" + env "b" * t ^ 2 ≠ 0 := by tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have q1 : env "a" + env "b" * t ^ 2 = env "a" * (1 + -(env "c" * t) ^ 2) := by linear_combination t ^ 2 * hc
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul (q1 ▸ q0)
  have q9 := mul_ne_zero t0 q0
  have hm : P.powDefined (env "d" * t) (env "m") := by tauto
  have d0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)
  have j1 := L.pow.defined_of_eq (q := env "m" + -1) (-1) hm (by push_cast; ring)
  have j2 := L.pow.pow_eq (p := env "m") (q := env "m" + -1) (-1) (mul_ne_zero d0 t0) (by push_cast; ring)
  have z0 : -1 + (env "c" * t)⁻¹ ≠ 0 := by
    intro h
    refine q0 ?_
    have h1 : (env "c" * t)⁻¹ = 1 := by linear_combination h
    rw [q1, inv_eq_one.1 h1]
    ring
  have h := hc'.sechAt R S u0 hf z0
  have e2 := X.sech h u0 hf
  obtain ⟨i1, i2⟩ := R.inv _ h.plus
  have i3 := i1.1
  have h2 := h.plus.2
  have m1 := h.minus.1
  have n1 := R.ne _ h.minus
  have n2 := R.ne _ h.plus
  have m2 := mul_ne_zero t0 n1
  have ac := mul_ne_zero a0 c0
  have r4 := R.sq _ h.minus
  have r5 := R.sq _ h.plus
  have e1 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  have q2 : 1 + -(env "c" * t) ^ 2 = I.root (1 + -(env "c" * t)) 2 ^ 2 * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [r4, r5]
    ring
  have q3 := q0
  rw [q1, q2] at q3
  refine ⟨fun _ => 0, fun _ => env "d" * (env "a" * env "c")⁻¹, fun _ => env "d" * (env "c")⁻¹, 0, fun v y z => by simp only [one_mul]; ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · simp only [one_mul, mul_one, e1, e2, i2, q1, q2, j2]
    clear hF
    generalize I.root (1 + -(env "c" * t)) 2 = s at *
    generalize I.root (1 + env "c" * t) 2 = r at *
    generalize P.pow (env "d" * t) (env "m") = Y
    field_simp
    try ring
  all_goals
    try simp only [one_mul, mul_one, e1]
    tauto

theorem neg_one_add_ne_complex (E : Ext ℂ) (u : ℂ) (h : (Interp.complex.withExt E).fnDefined .arccosh u) : -1 + u ≠ 0 := by
  have h' : u - 1 ∈ Complex.slitPlane := h
  rw [neg_add_eq_sub]
  exact Complex.slitPlane_ne_zero h'

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_rewrite (.realWith E) (InvCalc.realWith E) (ExpInverse.realWith E)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_rewrite (.complexWith E) (InvCalc.complexWith E) (ExpInverse.complexWith E)⟩

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_rewrite (.realWith E) (InvCalc.realWith E) (ExpInverse.realWith E)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_rewrite (.complexWith E) (InvCalc.complexWith E) (ExpInverse.complexWith E)⟩

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_rewrite (.realWith E) (InvCalc.realWith E) (ExpInverse.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_rewrite (.complexWith E) (InvCalc.complexWith E) (ExpInverse.complexWith E)⟩

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_rewrite (.realWith E) (InvCalc.realWith E) (ExpInverse.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_rewrite (.complexWith E) (InvCalc.complexWith E) (ExpInverse.complexWith E)⟩

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ => rule30_rewrite (.realWith E) (InvCalc.realWith E) (ExpInverse.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ => rule30_rewrite (.complexWith E) (InvCalc.complexWith E) (ExpInverse.complexWith E)⟩

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_rewrite (.realWith E) (InvCalc.realWith E) (ExpInverse.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_rewrite (.complexWith E) (InvCalc.complexWith E) (ExpInverse.complexWith E)⟩

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_rewrite (.realWith E) (CoshCalc.realWith E) (.real E) (.real E) (ExpInverse.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_rewrite (.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E)⟩

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_rewrite (.realWith E) (CoshCalc.realWith E) (.real E) (.real E) (ExpInverse.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads], fun E _ => rule31_rewrite (.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_rewrite (.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E) (neg_one_add_ne_complex E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_rewrite (.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E) (neg_one_add_ne_complex E)⟩

end OSR.Rubi.S7_5_2
