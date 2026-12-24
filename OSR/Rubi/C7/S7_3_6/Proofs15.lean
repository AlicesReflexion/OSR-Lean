module

public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LocallyConstantPowers
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ReciprocalLocalFactor
public import OSR.Toolkit.ReciprocalQuadratic
public import OSR.Toolkit.ScaledConjugatePowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: the substitution `y = 1/x` with a power of `1/x` in front of the integral

The factor in front, such as `(c x)^m (1/x)^m`, is constant only near each point.  Over ℂ the rules hold off the cut of `x`.  Over ℝ a
power of `1/x` has a value for `x > 0` only, unless the exponent is an integer; the forms `rule<n>_real_form` have powers of `|1/x|` and
hold for `x < 0` too. -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- One of `1 + w` and `1 - w` for `d = a c` or `d = -a c`. -/
private theorem sign_choice {F : Type} [Field F] {a c d t : F} (h : a ^ 2 * c ^ 2 + -1 * d ^ 2 = 0) (hU : c + d * t ≠ 0) (w0 : a * t ≠ 0) :
    d ≠ 0 ∧ (1 + c * (d * t)⁻¹ = 1 + (a * t)⁻¹ ∨ 1 + c * (d * t)⁻¹ = 1 + -(a * t)⁻¹) := by
  have a0 := left_ne_zero_of_mul w0
  have t0 := right_ne_zero_of_mul w0
  have hs : (a * c - d) * (a * c + d) = 0 := by linear_combination h
  have d0 : d ≠ 0 := fun hd => hU (by
    have hc : c = 0 := by simpa [hd, a0] using hs
    rw [hc, hd]
    ring)
  refine ⟨d0, (mul_eq_zero.1 hs).imp (fun h => ?_) fun h => ?_⟩
  · obtain rfl : d = a * c := by linear_combination -h
    have c0 := right_ne_zero_of_mul d0
    field_simp
  · obtain rfl : d = -(a * c) := by linear_combination h
    have c0 := right_ne_zero_of_mul (neg_ne_zero.1 d0)
    field_simp

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex := by
  refine ⟨by simp [Supported, rule52.heads], fun E _ => ⟨cutThin_of_moves (by decide), ?_⟩⟩
  have F := FunLaws.complexWith E
  have J := PowerIdentities.complexWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.complexWith E).pow (env "c" * v) (env "m") * (PowerExt.complexWith E).pow v⁻¹ (env "m"), fun t ht => ?_⟩
  simp only [rule52, CRule.offCut, cutAway] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.complexWith E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((half_complex t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExt.complexWith E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExt.complexWith E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExt.complexWith E).pow t⁻¹ (q + 2) = (PowerExt.complexWith E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have sC : SlopeAt (fun v => env "c" * v) _ t := (SlopeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((SlopeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, e1, dA]
    simp only [inv_pow]
    have y1 := y0 (env "m")
    generalize (PowerExt.complexWith E).pow t⁻¹ (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex := by
  refine ⟨by simp [Supported, rule53.heads], fun E _ => ⟨cutThin_of_moves (by decide), ?_⟩⟩
  have F := FunLaws.complexWith E
  have J := PowerIdentities.complexWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.complexWith E).pow (env "c" * v) (env "m") * (PowerExt.complexWith E).pow v⁻¹ (env "m"), fun t ht => ?_⟩
  simp only [rule53, CRule.offCut, cutAway] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.complexWith E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((half_complex t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExt.complexWith E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExt.complexWith E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExt.complexWith E).pow t⁻¹ (q + 2) = (PowerExt.complexWith E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have sC : SlopeAt (fun v => env "c" * v) _ t := (SlopeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((SlopeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, dA]
    have y1 := y0 (env "m")
    generalize (PowerExt.complexWith E).pow t⁻¹ (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex := by
  refine ⟨by simp [Supported, rule57.heads], fun E _ => ⟨cutThin_of_moves (by decide), ?_⟩⟩
  have F := FunLaws.complexWith E
  have J := PowerIdentities.complexWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.complexWith E).pow v⁻¹ (env "p") * (PowerExt.complexWith E).pow (env "c" + env "d" * v) (env "p") * ((PowerExt.complexWith E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rule57, CRule.offCut, cutAway] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hU, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.complexWith E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((half_complex t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExt.complexWith E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExt.complexWith E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExt.complexWith E).pow t⁻¹ (q + 2) = (PowerExt.complexWith E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  obtain ⟨d0, hV⟩ := sign_choice hc (L.pow.ne_zero _ _ hU) w0
  have dV : ∀ q, (PowerExt.complexWith E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    rcases hV with h | h <;> rw [h]
    exacts [C.left q, C.right q]
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have sV := SlopeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) v0
  have sU : SlopeAt (fun v => env "c" + env "d" * v) _ t := ((SlopeAt.const d0 t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((SlopeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sY.pow L (dY (env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, dA, eN]
    have y1 := y0 (env "p")
    generalize (PowerExt.complexWith E).pow t⁻¹ (env "p") = W at y1 ⊢
    generalize (PowerExt.complexWith E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex := by
  refine ⟨by simp [Supported, rule59.heads], fun E _ => ⟨cutThin_of_moves (by decide), ?_⟩⟩
  have F := FunLaws.complexWith E
  have J := PowerIdentities.complexWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.complexWith E).pow (env "d") (env "p") * (PowerExt.complexWith E).pow (env "e" * v) (env "m") * (PowerExt.complexWith E).pow v⁻¹ (env "m"), fun t ht => ?_⟩
  simp only [rule59, CRule.offCut, cutAway] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hm, hU⟩, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.complexWith E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((half_complex t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExt.complexWith E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExt.complexWith E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExt.complexWith E).pow t⁻¹ (q + 2) = (PowerExt.complexWith E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have sC : SlopeAt (fun v => env "e" * v) _ t := (SlopeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨hp, d0⟩ := hc
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + env "c" * t⁻¹ * (env "d")⁻¹)) := by field_simp; ring
  rw [eU] at hU
  simp only [eU]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (.inl hp) d0 rfl u1
  obtain ⟨y1, y2⟩ := u3 _ (dY (env "m" + 2))
  rw [show env "m" + 2 + env "p" = env "m" + env "p" + 2 by ring] at y1 y2
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((SlopeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (SlopeAt.const (L.pow_ne d1) t)).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, u2, y2, d3, eN, dA]
    have y1 := y0 (env "m")
    generalize (PowerExt.complexWith E).pow t⁻¹ (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

/-- Off the branch cut of the powers of `x`, over ℂ. -/
theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex := by
  refine ⟨by simp [Supported, rule60.heads], fun E _ => ⟨cutThin_of_moves (by decide), ?_⟩⟩
  have F := FunLaws.complexWith E
  have J := PowerIdentities.complexWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.complexWith E).pow (env "e" * v) (env "m") * (PowerExt.complexWith E).pow v⁻¹ (env "m" + env "p") * (PowerExt.complexWith E).pow (env "c" + env "d" * v) (env "p") * ((PowerExt.complexWith E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rule60, CRule.offCut, cutAway] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hm, hU⟩, w0, hs⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.complexWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.complexWith E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((half_complex t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExt.complexWith E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExt.complexWith E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExt.complexWith E).pow t⁻¹ (q + 2) = (PowerExt.complexWith E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have sC : SlopeAt (fun v => env "e" * v) _ t := (SlopeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨d0, hV⟩ := sign_choice hc (L.pow.ne_zero _ _ hU) w0
  have dV : ∀ q, (PowerExt.complexWith E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    rcases hV with h | h <;> rw [h]
    exacts [C.left q, C.right q]
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have sV := SlopeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) v0
  have sU : SlopeAt (fun v => env "c" + env "d" * v) _ t := ((SlopeAt.const d0 t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((((SlopeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m" + env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, dA, eN]
    have y1 := y0 (env "m" + env "p")
    generalize (PowerExt.complexWith E).pow t⁻¹ (env "m" + env "p") = W at y1 ⊢
    generalize (PowerExt.complexWith E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rule52_real_form : CRule := {rule52 with
  id := rule52.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.var "m"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule52_real_form` uses. -/
noncomputable def rule52_real_form.heads : List OSR.HeadSem := []

theorem rule52_real_form_v2fractional_real : CRule.HoldsFX rule52_real_form.heads rule52_real_form .real := by
  refine ⟨by simp [Supported, rule52_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.realWith E).pow (env "c" * v) (env "m") * (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v⁻¹) (env "m"), fun t ht => ?_⟩
  simp only [rule52_real_form, rule52] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : SlopeAt (fun v => env "c" * v) _ t := (SlopeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((SlopeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1]
    simp only [inv_pow]
    have y1 := y0 (env "m")
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t⁻¹) (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rule53_real_form : CRule := {rule53 with
  id := rule53.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.var "m"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule53_real_form` uses. -/
noncomputable def rule53_real_form.heads : List OSR.HeadSem := []

theorem rule53_real_form_v2fractional_real : CRule.HoldsFX rule53_real_form.heads rule53_real_form .real := by
  refine ⟨by simp [Supported, rule53_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.realWith E).pow (env "c" * v) (env "m") * (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v⁻¹) (env "m"), fun t ht => ?_⟩
  simp only [rule53_real_form, rule53] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : SlopeAt (fun v => env "c" * v) _ t := (SlopeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((SlopeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · simp only [inv_pow]
    have y1 := y0 (env "m")
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t⁻¹) (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rule57_real_form : CRule := {rule57 with
  id := rule57.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.var "p"))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule57_real_form` uses. -/
noncomputable def rule57_real_form.heads : List OSR.HeadSem := []

theorem rule57_real_form_v2fractional_real : CRule.HoldsFX rule57_real_form.heads rule57_real_form .real := by
  refine ⟨by simp [Supported, rule57_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v⁻¹) (env "p") * (PowerExt.realWith E).pow (env "c" + env "d" * v) (env "p") * ((PowerExt.realWith E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rule57_real_form, rule57] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  obtain ⟨d0, hV⟩ := sign_choice hc (L.pow.ne_zero _ _ hU) w0
  have dV : ∀ q, (PowerExt.realWith E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    rcases hV with h | h <;> rw [h]
    exacts [C.left q, C.right q]
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have sV := SlopeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) v0
  have sU : SlopeAt (fun v => env "c" + env "d" * v) _ t := ((SlopeAt.const d0 t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((SlopeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sY.pow L (dY (env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [eN]
    simp only [inv_pow]
    have y1 := y0 (env "p")
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t⁻¹) (env "p") = W at y1 ⊢
    generalize (PowerExt.realWith E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rule59_real_form : CRule := {rule59 with
  id := rule59.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.var "p"))) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .add (.var "p") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule59_real_form` uses. -/
noncomputable def rule59_real_form.heads : List OSR.HeadSem := []

theorem rule59_real_form_v2fractional_real : CRule.HoldsFX rule59_real_form.heads rule59_real_form .real := by
  refine ⟨by simp [Supported, rule59_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.realWith E).pow (env "d") (env "p") * (PowerExt.realWith E).pow (env "e" * v) (env "m") * (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v⁻¹) (env "m"), fun t ht => ?_⟩
  simp only [rule59_real_form, rule59] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : SlopeAt (fun v => env "e" * v) _ t := (SlopeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨hp, d0⟩ := hc
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + env "c" * t⁻¹ * (env "d")⁻¹)) := by field_simp; ring
  rw [eU] at hU
  simp only [eU]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (.inl hp) d0 rfl u1
  have q2 : (PowerExt.realWith E).powDefined t⁻¹ 2 := by simpa using L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have p2 : (PowerExt.realWith E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  obtain ⟨y1, y2⟩ := u3 2 q2
  rw [add_comm] at y1 y2
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((SlopeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (SlopeAt.const (L.pow_ne d1) t)).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m")))).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, d3, eN, p2]
    have y1 := y0 (env "m")
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t⁻¹) (env "m") = W at y1 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

/-- `|1/x|` for `1/x` in the powers. -/
def rule60_real_form : CRule := {rule60 with
  id := rule60.id ++ "_real_form"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.app2 .add (.var "m") (.var "p")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "m") (.var "p")))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule60_real_form` uses. -/
noncomputable def rule60_real_form.heads : List OSR.HeadSem := []

theorem rule60_real_form_v2fractional_real : CRule.HoldsFX rule60_real_form.heads rule60_real_form .real := by
  refine ⟨by simp [Supported, rule60_real_form.heads], fun E _ => ?_⟩
  have F := FunLaws.realWith E
  have J := PowerIdentities.realWith E
  have L := F.toLaws
  refine L.subst_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExt.realWith E).pow (env "e" * v) (env "m") * (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs v⁻¹) (env "m" + env "p") * (PowerExt.realWith E).pow (env "c" + env "d" * v) (env "p") * ((PowerExt.realWith E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rule60_real_form, rule60] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExt.realWith E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := slope_id t0
  have dY : ∀ q, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : SlopeAt (fun v => env "e" * v) _ t := (SlopeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  obtain ⟨d0, hV⟩ := sign_choice hc (L.pow.ne_zero _ _ hU) w0
  have dV : ∀ q, (PowerExt.realWith E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    rcases hV with h | h <;> rw [h]
    exacts [C.left q, C.right q]
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have sV := SlopeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_inverse_over _ _ t0) v0
  have sU : SlopeAt (fun v => env "c" + env "d" * v) _ t := ((SlopeAt.const d0 t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((((SlopeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m" + env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).deriv_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [eN]
    simp only [inv_pow]
    have y1 := y0 (env "m" + env "p")
    generalize (PowerExt.realWith E).pow ((Interp.real.withExt E).fn .abs t⁻¹) (env "m" + env "p") = W at y1 ⊢
    generalize (PowerExt.realWith E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, absDefined_real, t0, *]

end OSR.Rubi.S7_3_6
