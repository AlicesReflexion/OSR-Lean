module

public import OSR.Rubi.C2.S2_3.Lemmas
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.Exponential
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: `F^u` without a condition on `F`

Rules #12, #27, #28, #30, and #39 of the release, and #11, #23, and #24 of the list.  The exponent `u` is
not constant near any point, so `F^u` has a value near a point only if `F` is positive over ℝ, or off the
negative real axis over ℂ.  A condition such as `F > 0` is not needed. -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- If `F^(q v)` has a value near `t` and `q` is not constant there, then `F^p` has a value for every `p`,
and its derivative in `p` is `F^p ln F`. -/
def RigidBase (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t → (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
    (¬ ∀ᶠ v in 𝓝 t, q v = q t) → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p

theorem RigidBase.real : RigidBase Interp.real PowerExt.real := fun F q t hq h hc =>
  real_expo F ((real_rigid F q t hq h).resolve_right hc).1

theorem RigidBase.complex : RigidBase Interp.complex PowerExt.complex := fun F q t hq h hc => by
  obtain ⟨h0, h1⟩ := (complex_rigid F q t hq h).resolve_right hc
  exact ⟨h0, fun p => ⟨h1 p, (Complex.hasStrictDerivAt_const_cpow (Or.inl h0)).hasDerivAt⟩⟩

theorem not_constant {q : 𝕜 → 𝕜} {D t : 𝕜} (h : HasDerivAt q D t) (h0 : D ≠ 0) :
    ¬ ∀ᶠ v in 𝓝 t, q v = q t := fun hc =>
  h0 (h.unique ((hasDerivAt_const t (q t)).congr_of_eventuallyEq hc))

theorem add_one_ne (irr : ∀ y : 𝕜, ¬I.lt y y) {m : 𝕜} (h : I.lt m (-1)) : m + 1 ≠ 0 := fun h0 =>
  irr (-1) (by rwa [eq_neg_of_add_eq_zero_left h0] at h)

theorem pow_ne_zero_of_int (K : PowerCalc I P) {u n : 𝕜} (hu : u ≠ 0) (hn : ∃ k : ℤ, n = k) :
    P.pow u n ≠ 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [K.pow_int]
  exact zpow_ne_zero _ hu

/-- #12: integration by parts for `F^(a + b (c + d x)^n)`. -/
theorem rule12_holdsF (K : PowerCalc I P)
    (hr : RigidBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body
      rule12.result rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hn, hb, hd, -⟩ := hcs
  have hk : ∃ k : ℤ, n = k := ⟨k, (I.toInt?_eq _ _).1 hk⟩
  have hn : n ≠ 0 := fun h => irr 0 (h ▸ hn)
  obtain ⟨hC, hU⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  obtain ⟨hL, hD⟩ := hr F _ t (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a).continuousAt hU
    (not_constant (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a)
      (mul_ne_zero hb (div_ne_zero (mul_ne_zero (mul_ne_zero hn hd) (pow_ne_zero_of_int K hC0 hk)) hC0)))
  refine ⟨⟨hC, hU⟩, fun Φ h1 => ⟨⟨⟨⟨hC, hU⟩, Or.inl hd⟩, hL⟩, ?_⟩⟩
  refine ((((Toolkit.hasDerivAt_linear_of c d t).mul (Toolkit.hasDerivAt_expo hD
    (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  generalize P.pow F _ = U
  generalize P.pow (c + d * t) n = V
  generalize c + d * t = z at hC0 ⊢
  field_simp
  ring

/-- #11 of the list: integration by parts for `F^(a + b (c + d x)^n)`. -/
theorem rule12_listRule11_holdsF (K : PowerCalc I P)
    (hr : RigidBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    AntiderivRecHoldsF I P "x" rule12_listRule11.conditions
      rule12_listRule11.body
      rule12_listRule11.result rule12_listRule11.integrals := by
  intro env hcs t hF
  simp [rule12_listRule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hn, hb, hd, -⟩ := hcs
  have hk : ∃ k : ℤ, n = k := ⟨k, (I.toInt?_eq _ _).1 hk⟩
  have hn : n ≠ 0 := fun h => irr 0 (h ▸ hn)
  obtain ⟨hC, hU⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  obtain ⟨hL, hD⟩ := hr F _ t (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a).continuousAt hU
    (not_constant (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a)
      (mul_ne_zero hb (div_ne_zero (mul_ne_zero (mul_ne_zero hn hd) (pow_ne_zero_of_int K hC0 hk)) hC0)))
  refine ⟨⟨hC, hU⟩, fun Φ h1 => ⟨⟨⟨⟨hC, hU⟩, Or.inl hd⟩, hL⟩, ?_⟩⟩
  refine ((((Toolkit.hasDerivAt_linear_of c d t).mul (Toolkit.hasDerivAt_expo hD
    (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  generalize P.pow F _ = U
  generalize P.pow (c + d * t) n = V
  generalize c + d * t = z at hC0 ⊢
  field_simp
  ring

/-- #27: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^2)`. -/
theorem rule27_holdsF [CharZero 𝕜] (K : PowerCalc I P)
    (hr : RigidBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    AntiderivRecHoldsF I P "x" rule27.conditions
      rule27.body
      rule27.result rule27.integrals := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hm, hf, hb, hd, -⟩ := hcs
  have hm := add_one_ne irr hm
  obtain ⟨hX, hU⟩ := hF
  obtain ⟨hL, hD⟩ := hr F (fun v => a + b * (c + d * v) ^ 2) t (by fun_prop) hU fun h =>
    mul_ne_zero hb (pow_ne_zero 2 hd) (Toolkit.quadratic_rigid (a := a + b * c ^ 2) (b := 2 * b * c * d) (t := t)
      (h.mono fun v hv => (by ring : _ = a + b * (c + d * v) ^ 2).trans hv))
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine hXi.self_of_nhds).const_mul f).mul (Toolkit.hasDerivAt_expo hD
    (((Toolkit.hasDerivAt_square c d t).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  push_cast
  ring

/-- #23 of the list: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^2)`. -/
theorem rule27_listRule23_holdsF [CharZero 𝕜] (K : PowerCalc I P)
    (hr : RigidBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    AntiderivRecHoldsF I P "x" rule27_listRule23.conditions
      rule27_listRule23.body
      rule27_listRule23.result rule27_listRule23.integrals := by
  intro env hcs t hF
  simp [rule27_listRule23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hm, hf, hb, hd, -⟩ := hcs
  have hm := add_one_ne irr hm
  obtain ⟨hX, hU⟩ := hF
  obtain ⟨hL, hD⟩ := hr F (fun v => a + b * (c + d * v) ^ 2) t (by fun_prop) hU fun h =>
    mul_ne_zero hb (pow_ne_zero 2 hd) (Toolkit.quadratic_rigid (a := a + b * c ^ 2) (b := 2 * b * c * d) (t := t)
      (h.mono fun v hv => (by ring : _ = a + b * (c + d * v) ^ 2).trans hv))
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine hXi.self_of_nhds).const_mul f).mul (Toolkit.hasDerivAt_expo hD
    (((Toolkit.hasDerivAt_square c d t).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  push_cast
  ring

/-- #28: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^n)`. -/
theorem rule28_holdsF (K : PowerCalc I P)
    (hr : RigidBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) (two : ¬I.lt 2 0) :
    AntiderivRecHoldsF I P "x" rule28.conditions
      rule28.body
      rule28.result rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hn, hm, hf, hb, hd, -⟩ := hcs
  have hk : ∃ k : ℤ, n = k := ⟨k, (I.toInt?_eq _ _).1 hk⟩
  have hn : n ≠ 0 := fun h => two (h ▸ hn)
  have hm := add_one_ne irr hm
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  obtain ⟨hL, hD⟩ := hr F _ t (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a).continuousAt hU
    (not_constant (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a)
      (mul_ne_zero hb (div_ne_zero (mul_ne_zero (mul_ne_zero hn hd) (pow_ne_zero_of_int K hC0 hk)) hC0)))
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (Toolkit.hasDerivAt_expo hD
    (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

/-- #24 of the list: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^n)`. -/
theorem rule28_listRule24_holdsF (K : PowerCalc I P)
    (hr : RigidBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) (two : ¬I.lt 2 0) :
    AntiderivRecHoldsF I P "x" rule28_listRule24.conditions
      rule28_listRule24.body
      rule28_listRule24.result rule28_listRule24.integrals := by
  intro env hcs t hF
  simp [rule28_listRule24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hn, hm, hf, hb, hd, -⟩ := hcs
  have hk : ∃ k : ℤ, n = k := ⟨k, (I.toInt?_eq _ _).1 hk⟩
  have hn : n ≠ 0 := fun h => two (h ▸ hn)
  have hm := add_one_ne irr hm
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  obtain ⟨hL, hD⟩ := hr F _ t (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a).continuousAt hU
    (not_constant (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a)
      (mul_ne_zero hb (div_ne_zero (mul_ne_zero (mul_ne_zero hn hd) (pow_ne_zero_of_int K hC0 hk)) hC0)))
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (Toolkit.hasDerivAt_expo hD
    (((K.hasDerivAt_affine hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

/-- #30: raising the exponent of `e + f x` beside `F^(a + b/(c + d x))`. -/
theorem rule30_holdsF (K : PowerCalc I P)
    (hr : RigidBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    AntiderivRecHoldsF I P "x" rule30.conditions
      rule30.body
      rule30.result rule30.integrals := by
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hm, hf, hb, hd, -⟩ := hcs
  have hm := add_one_ne irr hm
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have hC0 := ne t hC.self_of_nhds
  have hE := (((Toolkit.hasDerivAt_linear_of c d t).inv hC0).const_mul b).const_add a
  obtain ⟨hL, hD⟩ := hr F _ t hE.continuousAt hU (not_constant hE
    (mul_ne_zero hb (div_ne_zero (neg_ne_zero.2 hd) (pow_ne_zero 2 hC0))))
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (Toolkit.hasDerivAt_expo hD
    ((((Toolkit.hasDerivAt_linear_of c d t).inv hC0).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

/-- #39: raising the exponent of `g + h x` beside `F^(e + f (a + b x)/(c + d x))`. -/
theorem rule39_holdsF (K : PowerCalc I P)
    (hr : RigidBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    AntiderivRecHoldsF I P "x" rule39.conditions
      rule39.body
      rule39.result rule39.integrals := by
  intro env hcs t hF
  simp [rule39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hbc, -, -, hm, hf, hf', -, hd, -⟩ := hcs
  have hm := add_one_ne irr hm
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_of_closed_neg_one h
  have hC0 := ne t hC.self_of_nhds
  have hE := (((Toolkit.hasDerivAt_linear_of a b t).const_mul f).mul
    ((Toolkit.hasDerivAt_linear_of c d t).inv hC0)).const_add e
  obtain ⟨hL, hD⟩ := hr F _ t hE.continuousAt hU (not_constant hE (fun h0 => by
    have h2 : f * (b * c + -(a * d)) = 0 := by
      generalize hw : c + d * t = w at hC0 h0
      simp only [Pi.inv_apply, hw] at h0
      field_simp at h0
      subst hw
      linear_combination h0
    exact mul_ne_zero hf' hbc h2))
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine hXi.self_of_nhds).mul (Toolkit.hasDerivAt_expo hD
    ((((Toolkit.hasDerivAt_linear_of a b t).const_mul f).mul
      ((Toolkit.hasDerivAt_linear_of c d t).inv hC0)).const_add e))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (g + h * t) m = V
  generalize g + h * t = z at hX0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hw
  ring

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rule12_holdsF PowerCalc.real RigidBase.real (fun y => lt_irrefl y)

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rule12_holdsF PowerCalc.complex RigidBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rule12_listRule11_fractional_real : rule12_listRule11.HoldsF .real :=
  rule12_listRule11_holdsF PowerCalc.real RigidBase.real (fun y => lt_irrefl y)

theorem rule12_listRule11_fractional_complex : rule12_listRule11.HoldsF .complex :=
  rule12_listRule11_holdsF PowerCalc.complex RigidBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rule27_fractional_real : rule27.HoldsF .real :=
  rule27_holdsF PowerCalc.real RigidBase.real (fun y => lt_irrefl y)

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  rule27_holdsF PowerCalc.complex RigidBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rule27_listRule23_fractional_real : rule27_listRule23.HoldsF .real :=
  rule27_listRule23_holdsF PowerCalc.real RigidBase.real (fun y => lt_irrefl y)

theorem rule27_listRule23_fractional_complex : rule27_listRule23.HoldsF .complex :=
  rule27_listRule23_holdsF PowerCalc.complex RigidBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rule28_fractional_real : rule28.HoldsF .real :=
  rule28_holdsF PowerCalc.real RigidBase.real (fun y => lt_irrefl y) (fun h => absurd h (by change ¬(2 : ℝ) < 0; norm_num))

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  rule28_holdsF PowerCalc.complex RigidBase.complex (fun y h => lt_irrefl _ h.2.2) (fun h => absurd h.2.2 (by norm_num))

theorem rule28_listRule24_fractional_real : rule28_listRule24.HoldsF .real :=
  rule28_listRule24_holdsF PowerCalc.real RigidBase.real (fun y => lt_irrefl y) (fun h => absurd h (by change ¬(2 : ℝ) < 0; norm_num))

theorem rule28_listRule24_fractional_complex : rule28_listRule24.HoldsF .complex :=
  rule28_listRule24_holdsF PowerCalc.complex RigidBase.complex (fun y h => lt_irrefl _ h.2.2) (fun h => absurd h.2.2 (by norm_num))

theorem rule30_fractional_real : rule30.HoldsF .real :=
  rule30_holdsF PowerCalc.real RigidBase.real (fun y => lt_irrefl y)

theorem rule30_fractional_complex : rule30.HoldsF .complex :=
  rule30_holdsF PowerCalc.complex RigidBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rule39_fractional_real : rule39.HoldsF .real :=
  rule39_holdsF PowerCalc.real RigidBase.real (fun y => lt_irrefl y)

theorem rule39_fractional_complex : rule39.HoldsF .complex :=
  rule39_holdsF PowerCalc.complex RigidBase.complex (fun y h => lt_irrefl _ h.2.2)

end

end OSR.Rubi.S2_3
