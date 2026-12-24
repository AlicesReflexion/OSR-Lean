module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_5.Stated
public import OSR.Rubi.C7.S7_2_5.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSplit
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: a locally constant factor before the integral

`(d + e x²)^p` with `e = -c² d`, or `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂`, is an integer power of
a constant times a locally constant factor times `(-1 + c x)^p (1 + c x)^p`. Over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule12_factor [CharZero 𝕜] (L : Laws I P) (cc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule12] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨⟨kd, j, hj⟩, he⟩ := hc
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  clear hF
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hN.self_of_nhds)
  obtain ⟨h1, -⟩ := cc.factors L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have dZ0 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Z0 := L.pow.ne_zero _ _ dZ0
  have ed : env "p" + -1 * I.ext.fn "k" [env "p"] = env "p" + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have dk0 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ0
  have H := CoshWeight.quadratic (a := 1) (b := 0) L cc c0 hN he Z0 (by simp)
  have hφ := H.factor dk0
  have eY : env "d" + env "e" * t ^ 2 = -1 * env "d" * ((1 + env "c" * t) * (-1 + env "c" * t)) := by linear_combination t ^ 2 * he
  have d0 : -1 * env "d" ≠ 0 := left_ne_zero_of_mul (eY ▸ Z0)
  have eK := congrArg (· ^ j) eY
  simp only [mul_zpow (-1 * env "d"), mul_zpow (1 + env "c" * t)] at eK
  have dK : P.powDefined (-1 * env "d") (I.ext.fn "k" [env "p"]) := hj ▸ L.pow.int_defined _ _ d0
  have qK : P.pow (-1 * env "d") (I.ext.fn "k" [env "p"]) = (-1 * env "d") ^ j := by rw [hj, L.pow.pow_int]
  have sh : ∀ z, z ≠ 0 → P.pow z (env "p") = P.pow z (env "p" + -1 * I.ext.fn "k" [env "p"]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y1 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).1
  have y2 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).2
  refine ⟨fun _ => 0, fun v => P.pow (-1 * env "d") (I.ext.fn "k" [env "p"]) * (P.pow (env "d" + env "e" * v ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) *
      (P.pow (1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (-1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]))⁻¹), 0, fun v z => by ring, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact (h1 _).1
  | exact (h1 _).2
  | exact .inr (h1 _).1
  | exact .inr (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hφ H hN
     beta_reduce
     rw [sh _ Z0, sh _ A0, sh _ B0, qK]
     generalize (env "d" + env "e" * t ^ 2) ^ j = k3 at *
     generalize (1 + env "c" * t) ^ j = k1 at *
     generalize (-1 + env "c" * t) ^ j = k2 at *
     generalize (-1 * env "d") ^ j = k5 at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z3 at *
     generalize P.pow (1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y3 at *
     generalize P.pow (-1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y4 at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = M at *
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     simp only [eK]
     field_simp
     ring)

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_factor (.realWith E) (CoshCalc.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_factor (.complexWith E) (CoshCalc.complexWith E)⟩

theorem rule13_factor [CharZero 𝕜] (L : Laws I P) (cc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨⟨kd, j, hj⟩, he⟩ := hc
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  clear hF
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hN.self_of_nhds)
  obtain ⟨h1, -⟩ := cc.factors L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have dZ0 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Z0 := L.pow.ne_zero _ _ dZ0
  have ed : env "p" + -1 * I.ext.fn "k" [env "p"] = env "p" + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have dk0 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ0
  have H := CoshWeight.quadratic (a := 1) (b := 0) L cc c0 hN he Z0 (by simp)
  have hφ := H.factor dk0
  have eY : env "d" + env "e" * t ^ 2 = -1 * env "d" * ((1 + env "c" * t) * (-1 + env "c" * t)) := by linear_combination t ^ 2 * he
  have d0 : -1 * env "d" ≠ 0 := left_ne_zero_of_mul (eY ▸ Z0)
  have eK := congrArg (· ^ j) eY
  simp only [mul_zpow (-1 * env "d"), mul_zpow (1 + env "c" * t)] at eK
  have dK : P.powDefined (-1 * env "d") (I.ext.fn "k" [env "p"]) := hj ▸ L.pow.int_defined _ _ d0
  have qK : P.pow (-1 * env "d") (I.ext.fn "k" [env "p"]) = (-1 * env "d") ^ j := by rw [hj, L.pow.pow_int]
  have sh : ∀ z, z ≠ 0 → P.pow z (env "p") = P.pow z (env "p" + -1 * I.ext.fn "k" [env "p"]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y1 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).1
  have y2 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).2
  refine ⟨fun _ => 0, fun v => P.pow (-1 * env "d") (I.ext.fn "k" [env "p"]) * (P.pow (env "d" + env "e" * v ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) *
      (P.pow (1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (-1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]))⁻¹), 0, fun v z => by ring, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact (h1 _).1
  | exact (h1 _).2
  | exact .inr (h1 _).1
  | exact .inr (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hφ H hN
     beta_reduce
     rw [sh _ Z0, sh _ A0, sh _ B0, qK]
     generalize (env "d" + env "e" * t ^ 2) ^ j = k3 at *
     generalize (1 + env "c" * t) ^ j = k1 at *
     generalize (-1 + env "c" * t) ^ j = k2 at *
     generalize (-1 * env "d") ^ j = k5 at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z3 at *
     generalize P.pow (1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y3 at *
     generalize P.pow (-1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y4 at *
     generalize I.ln (env "h" * P.pow (env "f" + env "g" * t) (env "m")) = M at *
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     simp only [eK]
     field_simp
     ring)

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_factor (.realWith E) (CoshCalc.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_factor (.complexWith E) (CoshCalc.complexWith E)⟩

theorem rule22_factor [CharZero 𝕜] (L : Laws I P) (cc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule22] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨⟨kd, j, hj⟩, h₁, h₂⟩ := hc
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  clear hF
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hN.self_of_nhds)
  obtain ⟨h1, -⟩ := cc.factors L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  replace h₁ : env "e1" = env "c" * env "d1" := by linear_combination h₁
  replace h₂ : env "e2" = -1 * env "c" * env "d2" := by linear_combination h₂
  have dZ0 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have Z0 := L.pow.ne_zero _ _ dZ0
  have dZ1 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have Z1 := L.pow.ne_zero _ _ dZ1
  have ed : env "p" + -1 * I.ext.fn "k" [env "p"] = env "p" + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have dk0 : P.powDefined (env "d1" + env "e1" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ0
  have dk1 : P.powDefined (env "d2" + env "e2" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ1
  have H := CoshWeight.split (a := 1) (b := 0) L cc c0 hN h₁ h₂ Z0 Z1 (by simp)
  have hφ := H.factor ⟨dk0, dk1⟩
  have eY : (env "d1" + env "e1" * t) * (env "d2" + env "e2" * t) = -1 * env "d1" * env "d2" * ((1 + env "c" * t) * (-1 + env "c" * t)) := by
    rw [h₁, h₂]
    ring
  have d0 : -1 * env "d1" * env "d2" ≠ 0 := left_ne_zero_of_mul (eY ▸ mul_ne_zero Z0 Z1)
  have eK := congrArg (· ^ j) eY
  simp only [mul_zpow (-1 * env "d1" * env "d2"), mul_zpow (1 + env "c" * t), mul_zpow (env "d1" + env "e1" * t)] at eK
  have dK : P.powDefined (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) := hj ▸ L.pow.int_defined _ _ d0
  have qK : P.pow (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) = (-1 * env "d1" * env "d2") ^ j := by rw [hj, L.pow.pow_int]
  have sh : ∀ z, z ≠ 0 → P.pow z (env "p") = P.pow z (env "p" + -1 * I.ext.fn "k" [env "p"]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y1 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).1
  have y2 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).2
  refine ⟨fun _ => 0, fun v => P.pow (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) * (P.pow (env "d1" + env "e1" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (env "d2" + env "e2" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) *
      (P.pow (1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (-1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]))⁻¹), 0, fun v z => by ring, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact (h1 _).1
  | exact (h1 _).2
  | exact .inr (h1 _).1
  | exact .inr (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hφ H hN
     beta_reduce
     rw [sh _ Z0, sh _ Z1, sh _ A0, sh _ B0, qK]
     generalize (env "d1" + env "e1" * t) ^ j = k3 at *
     generalize (env "d2" + env "e2" * t) ^ j = k4 at *
     generalize (1 + env "c" * t) ^ j = k1 at *
     generalize (-1 + env "c" * t) ^ j = k2 at *
     generalize (-1 * env "d1" * env "d2") ^ j = k5 at *
     generalize P.pow (env "d1" + env "e1" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z3 at *
     generalize P.pow (env "d2" + env "e2" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z4 at *
     generalize P.pow (1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y3 at *
     generalize P.pow (-1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y4 at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = M at *
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     field_simp
     linear_combination -(z3 * z4 * M * N) * eK)

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_factor (.realWith E) (CoshCalc.realWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_factor (.complexWith E) (CoshCalc.complexWith E)⟩

theorem rule24_factor [CharZero 𝕜] (L : Laws I P) (cc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule24] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨⟨kd, j, hj⟩, h₁, h₂⟩ := hc
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  clear hF
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hN.self_of_nhds)
  obtain ⟨h1, -⟩ := cc.factors L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  replace h₁ : env "e1" = env "c" * env "d1" := by linear_combination h₁
  replace h₂ : env "e2" = -1 * env "c" * env "d2" := by linear_combination h₂
  have dZ0 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have Z0 := L.pow.ne_zero _ _ dZ0
  have dZ1 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have Z1 := L.pow.ne_zero _ _ dZ1
  have ed : env "p" + -1 * I.ext.fn "k" [env "p"] = env "p" + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have dk0 : P.powDefined (env "d1" + env "e1" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ0
  have dk1 : P.powDefined (env "d2" + env "e2" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ1
  have H := CoshWeight.split (a := 1) (b := 0) L cc c0 hN h₁ h₂ Z0 Z1 (by simp)
  have hφ := H.factor ⟨dk0, dk1⟩
  have eY : (env "d1" + env "e1" * t) * (env "d2" + env "e2" * t) = -1 * env "d1" * env "d2" * ((1 + env "c" * t) * (-1 + env "c" * t)) := by
    rw [h₁, h₂]
    ring
  have d0 : -1 * env "d1" * env "d2" ≠ 0 := left_ne_zero_of_mul (eY ▸ mul_ne_zero Z0 Z1)
  have eK := congrArg (· ^ j) eY
  simp only [mul_zpow (-1 * env "d1" * env "d2"), mul_zpow (1 + env "c" * t), mul_zpow (env "d1" + env "e1" * t)] at eK
  have dK : P.powDefined (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) := hj ▸ L.pow.int_defined _ _ d0
  have qK : P.pow (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) = (-1 * env "d1" * env "d2") ^ j := by rw [hj, L.pow.pow_int]
  have sh : ∀ z, z ≠ 0 → P.pow z (env "p") = P.pow z (env "p" + -1 * I.ext.fn "k" [env "p"]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y1 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).1
  have y2 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).2
  refine ⟨fun _ => 0, fun v => P.pow (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) * (P.pow (env "d1" + env "e1" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (env "d2" + env "e2" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) *
      (P.pow (1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (-1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]))⁻¹), 0, fun v z => by ring, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact (h1 _).1
  | exact (h1 _).2
  | exact .inr (h1 _).1
  | exact .inr (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hφ H hN
     beta_reduce
     rw [sh _ Z0, sh _ Z1, sh _ A0, sh _ B0, qK]
     generalize (env "d1" + env "e1" * t) ^ j = k3 at *
     generalize (env "d2" + env "e2" * t) ^ j = k4 at *
     generalize (1 + env "c" * t) ^ j = k1 at *
     generalize (-1 + env "c" * t) ^ j = k2 at *
     generalize (-1 * env "d1" * env "d2") ^ j = k5 at *
     generalize P.pow (env "d1" + env "e1" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z3 at *
     generalize P.pow (env "d2" + env "e2" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z4 at *
     generalize P.pow (1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y3 at *
     generalize P.pow (-1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y4 at *
     generalize I.ln (env "h" * P.pow (env "f" + env "g" * t) (env "m")) = M at *
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     field_simp
     linear_combination -(z3 * z4 * M * N) * eK)

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_factor (.realWith E) (CoshCalc.realWith E)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_factor (.complexWith E) (CoshCalc.complexWith E)⟩

noncomputable def rule17.heads : List OSR.HeadSem := []

theorem rule17_split [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  clear hF
  simp only [rule17] at hc ht ⊢
  read_rule at hc ht ⊢
  have key : ∀ z, P.powDefined z (env "p") → I.rootDefined z 2 ∧ P.powDefined z (env "p" + -1 * 1 * 2⁻¹) ∧
      P.pow z (env "p") = P.pow z (env "p" + -1 * 1 * 2⁻¹) * I.root z 2 := fun z h => by
    have z0 := L.pow.ne_zero _ _ h
    have hr := H _ _ h hc
    have h1 := L.root_pow _ (env "p" + -1 * 1 * 2⁻¹) hr z0
    refine ⟨hr, h1, ?_⟩
    rw [← L.pow_half _ z0, ← (L.alg.add _ _ (2⁻¹ : 𝕜) h1 (L.root_pow _ _ hr z0)).2]
    congr 1
    ring
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  obtain ⟨u1, u2, u3⟩ := key _ (by tauto : P.powDefined (env "d1" + env "e1" * t) (env "p"))
  obtain ⟨v1, v2, v3⟩ := key _ (by tauto : P.powDefined (env "d2" + env "e2" * t) (env "p"))
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [u3, v3]
     ring)

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_split (.realWith E) root_of_not_int_real⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_split (.complexWith E) root_of_not_int_complex⟩

end

end OSR.Rubi.S7_2_5
