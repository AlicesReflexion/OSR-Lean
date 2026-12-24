module

public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rubi.C5.S5_3_6.Stated2
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.ExponentialPowerQuadratic
public import OSR.Toolkit.LocallyConstantOffCut
public import OSR.Toolkit.LocallyConstantPowers
public import OSR.Toolkit.LocallyConstantScale

@[expose] public section

/-! # Rubi section 5.3.6: factors with an integer part of the exponent, or with two conjugate factors -/

namespace OSR.Rubi.S5_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false


private theorem pair_cancel {𝕜 : Type} [Field 𝕜] {x y z w u e : 𝕜} (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    0 + x * y * (z * w)⁻¹ * (u * x⁻¹ * z * w * e) = u * y * e := by field_simp; ring

theorem rule50_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule50] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨k, hk⟩, dz⟩ := hc
  obtain ⟨⟨hu, hU⟩, w0, hA⟩ := ht
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have U0 := L.pow.ne_zero _ _ hU
  have e1 : env "c" + env "d" * t = env "d" * (t * (1 + env "c" * (env "d" * t)⁻¹)) := by
    field_simp
    ring
  have Z0 : 1 + env "c" * (env "d" * t)⁻¹ ≠ 0 := fun h => U0 (by rw [e1, h]; ring)
  have h1 := zpow_ne_zero k dz
  have h2 := zpow_ne_zero k t0
  have h3 := zpow_ne_zero k Z0
  simp only [hk, L.pow.pow_int] at hU ⊢
  have dx := L.pow.int_defined t (k) t0
  have dZ := L.pow.int_defined _ k Z0
  have dd := L.pow.int_defined _ k dz
  refine ⟨fun _ => 0, fun _ => env "d" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨hu, dx⟩, mul_ne_zero dz t0, dZ⟩, w0, hA⟩, dd, ?_⟩
  rw [e1, zero_add]
  simp only [mul_zpow]
  ring

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun E _ => rule50_holdsF (Laws.realWith E)⟩

theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  ⟨by simp [Supported, rule50.heads], fun E _ => rule50_holdsF (Laws.complexWith E)⟩

theorem rule65_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule65.conditions rule65.body rule65.result rule65.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule65] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hd, k, hk⟩ := hc
  obtain ⟨⟨hu, hU⟩, w0, hA⟩ := ht
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have U0 := L.pow.ne_zero _ _ hU
  have dz : env "d" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => U0 ?_
    rw [hd, h]; ring
  have e1 : env "c" + env "d" * t ^ 2 = env "d" * (t * t * (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹)) := by
    rw [hd]
    field_simp
    ring
  have Z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := fun h => U0 (by rw [e1, h]; ring)
  have h1 := zpow_ne_zero k dz
  have h2 := zpow_ne_zero k t0
  have h3 := zpow_ne_zero k Z0
  have e2 : (2 : 𝕜) * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  simp only [hk, e2, L.pow.pow_int] at hU ⊢
  have dx := L.pow.int_defined t (2 * k) t0
  have dZ := L.pow.int_defined _ k Z0
  have dd := L.pow.int_defined _ k dz
  refine ⟨fun _ => 0, fun _ => env "d" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨hu, .inr dx⟩, mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 t0), dZ⟩, w0, hA⟩, dd, ?_⟩
  rw [e1, zero_add]
  simp only [mul_zpow, two_mul, zpow_add₀ t0]
  ring

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads], fun E _ => rule65_holdsF (Laws.realWith E)⟩

theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex :=
  ⟨by simp [Supported, rule65.heads], fun E _ => rule65_holdsF (Laws.complexWith E)⟩

theorem rule31_splits {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    Splits I P rule31.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.get 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rule31_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (S : SplitLaws P) {G : Expr}
    (hG : OffCut P S rule31.body G (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2))
      (.pow (.var "x") (.int 2))))) :
    AntiderivRecHoldsF I P "x" rule31.conditions G rule31.result rule31.integrals :=
  S.rule_parts L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.continuousIn L (by decide))
    (rule31_splits L)

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads], fun E _ =>
    rule31_holdsF (Laws.realWith E) (.ofMonomial (.realWith E) (.realWith E) (lnDefined_realWith E))
      (offCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  holdsFX_split (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [Supported, rule31.heads]) (fun E => rule31_splits (Laws.complexWith E))
    fun E => rule31_holdsF (Laws.complexWith E) (.complex E) (offCut_complex E _ _)

/-- Off the cut of the factors `1 - i a x` and `1 + i a x`, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule30.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule30.heads) (by simp [rule30.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  simp only [rule30, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hsz⟩ := ht
  obtain ⟨hk, hd, hc0⟩ := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hsz
  replace X := X (env "n") _ rfl
  have eA : ∀ v : ℂ, 1 + -1 * Complex.I * env "a" * v = 1 + -(Complex.I * (env "a" * v)) := fun v => by ring
  have eB : ∀ v : ℂ, 1 + Complex.I * env "a" * v = 1 + Complex.I * (env "a" * v) := fun v => by ring
  have eZ : ∀ v : ℂ, 1 + env "a" ^ 2 * v ^ 2 = 1 + (env "a" * v) ^ 2 := fun v => by ring
  simp only [hi, eA, eB, eZ]
  have hZ : ∀ v : ℂ, HasDerivAt (fun v => 1 + (env "a" * v) ^ 2) (2 * env "a" ^ 2 * v) v := fun v =>
    (hasDerivAt_quadratic 1 (env "a" ^ 2) v).congr_of_eventuallyEq (.of_forall fun v => by ring)
  obtain ⟨kd, j, hj⟩ := hk
  generalize (offLog E).ext.fn "k" [env "p"] = K at *
  subst hj
  have z0 := Complex.slitPlane_ne_zero hsz
  have U0 := L.pow.ne_zero _ _ hU
  have sZ := SlopeAt.of_deriv (hZ t) z0
  have eU : ∀ v, env "c" + env "d" * v ^ 2 = env "c" * (1 + (env "a" * v) ^ 2) := fun v => by rw [hd]; ring
  have sU : SlopeAt (fun v => env "c" + env "d" * v ^ 2) _ t := ((SlopeAt.const hc0 t).mul sZ).congr (.of_forall eU)
  obtain ⟨dU, pU⟩ := L.pow_exponent_split (u := env "c" + env "d" * t ^ 2) (p := env "p") (k := j) rfl hU
  obtain ⟨-, pZ⟩ := L.pow_exponent_split (u := 1 + (env "a" * t) ^ 2) (p := env "p") (k := j) rfl (C.prod _).1
  have dφ := (L.deriv_ratio sU sZ dU (C.prod (env "p" + -1 * (j : ℂ))).1 (by ring)).const_mul (env "c" ^ j)
  rw [mul_zero] at dφ
  have e1 := C.both L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  have cj := zpow_ne_zero j hc0
  have zj := zpow_ne_zero j z0
  have dc := L.pow.int_defined _ j hc0
  refine ⟨fun _ => 0, fun v => (offLogPower E).pow (env "c") j * (offLogPower E).pow (env "c" + env "d" * v ^ 2) (env "p" + -1 * (j : ℂ)) *
    ((offLogPower E).pow (1 + -(Complex.I * (env "a" * v))) (env "p" + -1 * (j : ℂ)) * (offLogPower E).pow (1 + Complex.I * (env "a" * v)) (env "p" + -1 * (j : ℂ)))⁻¹, 0,
    fun v z => by ring, hasDerivAt_const _ _, dφ.congr_of_eventuallyEq (hN.mono fun v hv => ?_), ?_, ?_, ?_⟩
  · simp only [((conjugatePowers_arctan E hv).1.prod _).2, L.pow.pow_int]
    ring
  · simp [hu, hi', C.left, C.right]
  · have dU' := dU
    rw [neg_one_mul] at dU'
    simp [dc, dU', kd, hi', C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _)]
  · rw [mul_assoc ((offLog E).ext.fn "u" [t]) ((offLogPower E).pow (1 + -(Complex.I * (env "a" * t))) _), ← e1]
    beta_reduce
    rw [← (C.prod _).2, L.pow.pow_int, pU, pZ, X]
    have zp := L.pow_ne (C.prod (env "p" + -1 * (j : ℂ))).1
    rw [eU t, mul_zpow]
    generalize (offLogPower E).pow (env "c" * _) _ = y
    generalize (offLogPower E).pow (1 + (env "a" * t) ^ 2) (env "p" + -1 * (j : ℂ)) = z at *
    generalize (1 + (env "a" * t) ^ 2) ^ j = w at *
    generalize (offLogPower E).pow _ _ * ((offLogPower E).pow _ _)⁻¹ = e
    field_simp
    ring

/-- Off the cuts of `x` and of the factors `1 - i a x` and `1 + i a x`, over ℂ. -/
theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule35.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_cons_of_deriv (cutThin_arctan (c := "a") (by decide) (by decide)) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩) fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule35.heads) (by simp [rule35.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  simp only [rule35, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, _⟩, hsx, hsz⟩ := ht
  have hd := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hsz
  replace X := X (env "n") _ rfl
  have eA : ∀ v : ℂ, 1 + -1 * Complex.I * env "a" * v = 1 + -(Complex.I * (env "a" * v)) := fun v => by ring
  have eB : ∀ v : ℂ, 1 + Complex.I * env "a" * v = 1 + Complex.I * (env "a" * v) := fun v => by ring
  have eZ : ∀ v : ℂ, 1 + env "a" ^ 2 * v ^ 2 = 1 + (env "a" * v) ^ 2 := fun v => by ring
  simp only [hi, eA, eB, eZ]
  have hZ : ∀ v : ℂ, HasDerivAt (fun v => 1 + (env "a" * v) ^ 2) (2 * env "a" ^ 2 * v) v := fun v =>
    (hasDerivAt_quadratic 1 (env "a" ^ 2) v).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := slope_id t0
  have sZ := SlopeAt.of_deriv (hZ t) (Complex.slitPlane_ne_zero hsz)
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dX : ∀ q, (offLogPower E).powDefined t q := fun q => .inl hsx
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne (C.prod (env "p")).1
  have dφ := L.deriv_mul_ratio sX sU sZ (dX (2 * env "p")) hU (C.prod (env "p")).1 (by ring)
  have e1 := C.right_only L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := Complex.I * env "n" * 2⁻¹ + env "p") (s := Complex.I * env "n") (by ring) (by ring)
  refine ⟨fun _ => 0, _, 0, fun v z => by rw [zero_add], hasDerivAt_const _ _, dφ, ?_, ?_, ?_⟩
  · simp [hu, hi', dX, X0, C.left, C.right, (C.prod _).1, L.pow_ne (C.right _)]
  · simp [q0, hU, dX, (C.prod _).1, Z0]
  · rw [X]
    have Y0 := L.pow_ne (C.right (Complex.I * env "n"))
    generalize (offLogPower E).pow t _ = x at *
    generalize (offLogPower E).pow (1 + (env "a" * t) ^ 2) (env "p") = z at *
    generalize (offLogPower E).pow (1 + (env "a" * t) ^ 2) _ = z2 at *
    generalize (offLogPower E).pow (_ + _ * _) _ = y
    generalize (offLogPower E).pow _ _ * ((offLogPower E).pow _ _)⁻¹ = e at *
    generalize (offLogPower E).pow _ _ = w at *
    rw [zero_add, show e = z⁻¹ * (z * e) by field_simp, e1]
    field_simp

/-- Off the cuts of `x` and of the factors `1 - i a x` and `1 + i a x`, over ℂ. -/
theorem listRule33_v2fractional_complex : CRule.HoldsFX listRule33.heads listRule33 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, listRule33.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_cons_of_deriv (cutThin_arctan (c := "a") (by decide) (by decide)) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩) fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := listRule33.heads) (by simp [listRule33.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  simp only [listRule33, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, hA⟩, hsx, hsz⟩ := ht
  have hd := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hsz
  replace X := X (env "n") _ rfl
  have eA : ∀ v : ℂ, 1 + -1 * Complex.I * env "a" * v = 1 + -(Complex.I * (env "a" * v)) := fun v => by ring
  have eB : ∀ v : ℂ, 1 + Complex.I * env "a" * v = 1 + Complex.I * (env "a" * v) := fun v => by ring
  have eZ : ∀ v : ℂ, 1 + env "a" ^ 2 * v ^ 2 = 1 + (env "a" * v) ^ 2 := fun v => by ring
  simp only [hi, eA, eB, eZ]
  have hZ : ∀ v : ℂ, HasDerivAt (fun v => 1 + (env "a" * v) ^ 2) (2 * env "a" ^ 2 * v) v := fun v =>
    (hasDerivAt_quadratic 1 (env "a" ^ 2) v).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := slope_id t0
  have sZ := SlopeAt.of_deriv (hZ t) (Complex.slitPlane_ne_zero hsz)
  have sU : SlopeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((SlopeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dX : ∀ q, (offLogPower E).powDefined t q := fun q => .inl hsx
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne (C.prod (env "p")).1
  have dφ := L.deriv_mul_ratio sX sU sZ (dX (2 * env "p")) hU (C.prod (env "p")).1 (by ring)
  refine ⟨fun _ => 0, fun v => (offLogPower E).pow v (2 * env "p") * (offLogPower E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") *
    ((offLogPower E).pow (1 + -(Complex.I * (env "a" * v))) (env "p") * (offLogPower E).pow (1 + Complex.I * (env "a" * v)) (env "p"))⁻¹, 0,
    fun v z => by ring, hasDerivAt_const _ _, dφ.congr_of_eventuallyEq (hN.mono fun v hv => ?_), ?_, ?_, ?_⟩
  · simp only [((conjugatePowers_arctan E hv.2).1.prod _).2]
  · simp [hu, hi', dX, X0, C.left, C.right, hA]
  · simp [q0, hU, hi', dX, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _)]
  · have h1 := L.pow_ne (C.left (env "p"))
    have h2 := L.pow_ne (C.right (env "p"))
    exact pair_cancel X0 h1 h2

/-- Off the cut of the factors `1 - i/(a x)` and `1 + i/(a x)`, over ℂ. -/
theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule33.heads, Heads.imaginaryUnit])
    (fun E => cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
      refine ⟨fun v => -(2 * (env "a" ^ 2)⁻¹ * (v ^ 3)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rule33] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, q0, hU⟩, hA⟩ := hv
      have v0 : v ≠ 0 := fun h => q0 (by rw [h]; ring)
      have a0 := hc.2.2.2
      exact ⟨mul_ne_zero a0 v0, (hasDerivAt_inverse_square 1 (env "a" ^ 2)⁻¹ v0).congr_of_eventuallyEq (.of_forall fun v => by
        simp only [mul_inv, mul_pow, inv_pow]), neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero
          (inv_ne_zero (pow_ne_zero 2 a0))) (inv_ne_zero (pow_ne_zero 3 v0)))⟩) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule33.heads) (by simp [rule33.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  simp only [rule33, forall_eq] at hc ht ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at ht
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, hA⟩, hsz⟩ := ht
  obtain ⟨hd, hp, hc0, a0⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have C0 := (conjugatePowers_arctan E hsz).1
  have C : ConjugatePowers (PowerExt.complexWith E) (1 + -(Complex.I * (env "a" * t)⁻¹)) (1 + Complex.I * (env "a" * t)⁻¹)
    (1 + (env "a" * t)⁻¹ ^ 2) := ⟨C0.base, C0.left, C0.right, C0.prod⟩
  have eA : 1 + -1 * Complex.I * (env "a" * t)⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by ring
  obtain ⟨d1, d2, e2⟩ := L.split_constant (PowerIdentities.complexWith E) (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by
    have h : env "c" = env "a" ^ 2 * env "d" := by linear_combination hd
    rw [h]
    field_simp) hU
  simp only [hi, eA]
  refine ⟨fun _ => 0, fun _ => (PowerExt.complexWith E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, hu, hi', a0, t0, hA, C.left, C.right]
  · simp [d1]
  · rw [e2, (C.prod _).2]
    ring

end OSR.Rubi.S5_3_6
