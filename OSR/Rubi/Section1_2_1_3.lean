module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp40Algebra
public import OSR.Handoff.Lp44Algebra
public import OSR.Handoff.ConstantFactor
public import OSR.Handoff.Lp41AlgebraRepairs
public import OSR.Handoff.Lp50Algebra
public import OSR.Handoff.Lp51Algebra
public import OSR.IntegrationNum1.TrinomialProducts

@[expose] public section

/-! # RUBI 4.17.3.0 §1.2.1.3: two affine powers and a quadratic power -/

namespace OSR.Rubi.Section1_2_1_3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR.Lp44Algebra (r1213c9)
open OSR.MixedTransfer
open OSR.AffineTransfer (combine increment offset ratio)
open OSR.LinearParts (affine)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Distribute the quadratic across the residuals without changing either exponent. -/
private theorem r1213c9_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1213c9.conditions r1213c9.body r1213c9.result
      r1213c9.integrals := by
  intro env _ t hF
  simp [r1213c9, DefinedF, evalF, recEnv] at hF ⊢
  refine ⟨hF, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul (env "b")).add h2 using 1
  ring

theorem r1213c9_holdsF_real : r1213c9.HoldsF .real :=
  r1213c9_holdsF Interp.real PowerExt.real

theorem r1213c9_holdsF_complex : r1213c9.HoldsF .complex :=
  r1213c9_holdsF Interp.complex PowerExt.complex

variable [CharZero 𝕜]

/-- Transfer a linear factor by increasing the exponent of the first affine base by one. -/
private theorem quadraticTransfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cs : List Cond) (he_mem : Cond.ne (.var "e") (.int 0) ∈ cs) :
    AntiderivRecHoldsF I P "x" cs quadraticTransfer.body quadraticTransfer.result
      quadraticTransfer.integrals := by
  intro env hcs t hF
  have he := hcs _ he_mem
  norm_num [CondF, DefinedF, evalF] at he
  simp [quadraticTransfer, weighted, quadratic, affine, combine, offset, ratio, increment,
    DefinedF, evalF, recEnv] at hF ⊢
  obtain ⟨hL, hQ⟩ := hF
  refine ⟨⟨⟨hL, hQ⟩, ⟨hL.mono fun _ h => K.defined_add_one h, hQ⟩⟩,
    fun Φ h1 h2 => ⟨Or.inl he, ?_⟩⟩
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  rw [K.pow_add_one m (K.ne_zero _ _ hL.self_of_nhds)] at h2
  simp only [K.pow_neg_one]
  convert (h1.const_mul (f - d * (g * e⁻¹))).add (h2.const_mul (g * e⁻¹)) using 1
  rw [OSR.AffineTransfer.exchange d e f g t he]
  ring

theorem negativePoleTransfer_holdsF_real : negativePoleTransfer.HoldsF .real :=
  quadraticTransfer_holdsF Interp.real PowerExt.real PowerCalc.real _ (by simp [negativePoleTransfer])

theorem negativePoleTransfer_holdsF_complex : negativePoleTransfer.HoldsF .complex :=
  quadraticTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ (by simp [negativePoleTransfer])

theorem negativeQuadraticTransfer_holdsF_real : negativeQuadraticTransfer.HoldsF .real :=
  quadraticTransfer_holdsF Interp.real PowerExt.real PowerCalc.real _ (by simp [negativeQuadraticTransfer])

theorem negativeQuadraticTransfer_holdsF_complex : negativeQuadraticTransfer.HoldsF .complex :=
  quadraticTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ (by simp [negativeQuadraticTransfer])

theorem quadraticTransfer_holdsF_real : quadraticTransfer.HoldsF .real :=
  quadraticTransfer_holdsF Interp.real PowerExt.real PowerCalc.real _ (by simp [quadraticTransfer])

theorem quadraticTransfer_holdsF_complex : quadraticTransfer.HoldsF .complex :=
  quadraticTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ (by simp [quadraticTransfer])

open OSR.ConstantFactor (twoFactors twoPowers onePower scalar)
open OSR.Lp41Algebra (r1213c28)
open OSR.Lp41AlgebraRepairs (r1213c28Nondeg)
open OSR.Lp51Algebra (r1213c35 r1213c35Nondeg)
open OSR.IntegrationNum1 (rubi1213r5Nondeg rubi1213r6Nondeg rubi1213r7Nondeg)

omit [CharZero 𝕜] in
private theorem twoFactors_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" twoFactors.conditions twoFactors.body twoFactors.result
      twoFactors.integrals := by
  intro env hcs t hF
  simp [twoFactors, twoPowers, onePower, scalar, quadratic, affine, DefinedF, evalF,
    CondF, recEnv, K.pow_two] at hcs hF ⊢
  obtain ⟨hb, -, hc⟩ := hcs
  simp [hc] at hb hF ⊢
  simp [hb] at hF ⊢
  refine ⟨hF.1, fun Φ h1 => ⟨hF.2, ?_⟩⟩
  simpa only [mul_comm (P.pow (env "a") (env "p"))] using
    h1.const_mul (P.pow (env "a") (env "p"))

theorem twoFactors_holdsF_real : twoFactors.HoldsF .real :=
  twoFactors_holdsF Interp.real PowerExt.real PowerCalc.real

theorem twoFactors_holdsF_complex : twoFactors.HoldsF .complex :=
  twoFactors_holdsF Interp.complex PowerExt.complex PowerCalc.complex

private theorem r1213c35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" r1213c35Nondeg.conditions r1213c35Nondeg.body
      r1213c35Nondeg.result r1213c35Nondeg.integrals := by
  intro env hcs t hF
  simp [r1213c35Nondeg, r1213c35, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
  obtain ⟨hrel, -, hd, he⟩ := hcs
  obtain ⟨⟨hM, hQ⟩, hL⟩ := hF
  refine ⟨⟨⟨⟨Or.inl hd, Or.inl he⟩, hM⟩, hQ.mono fun _ h => K.defined_add_neg_one h⟩,
    fun Φ h1 => ?_⟩
  have hL0 := K.ne_of_closed_neg_one hL.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have factor : (d + e * t) * (a / d + c * t / e) = a + b * t + c * t ^ 2 := by
    field_simp
    linear_combination t * hrel
  rw [K.pow_neg_one, K.pow_neg_one, K.pow_add_neg_one p hQ0] at h1
  convert h1 using 1
  rw [K.pow_neg_one]
  have hdiv : (a * d⁻¹ + c * t * e⁻¹) / (a + b * t + c * t ^ 2) = (d + e * t)⁻¹ := by
    apply (div_eq_iff hQ0).2
    rw [← factor, inv_mul_cancel_left₀ hL0, div_eq_mul_inv, div_eq_mul_inv]
  rw [show (a * d⁻¹ + c * t * e⁻¹) * P.pow (f + g * t) n *
      (P.pow (a + b * t + c * t ^ 2) p / (a + b * t + c * t ^ 2)) =
      P.pow (f + g * t) n * P.pow (a + b * t + c * t ^ 2) p *
        ((a * d⁻¹ + c * t * e⁻¹) / (a + b * t + c * t ^ 2)) by ring, hdiv]

theorem r1213c35Nondeg_holdsF_real : r1213c35Nondeg.HoldsF .real :=
  r1213c35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1213c35Nondeg_holdsF_complex : r1213c35Nondeg.HoldsF .complex :=
  r1213c35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
private theorem quadratic_deriv (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  convert (((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c) using 1; ring

omit [CharZero 𝕜] in
private theorem r1213c28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" r1213c28Nondeg.conditions r1213c28Nondeg.body
      r1213c28Nondeg.result := by
  intro env hcs t hF
  simp [r1213c28Nondeg, r1213c28, CondF, DefinedF, evalF, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨eq0, eq1, hnz⟩ := hcs
  obtain ⟨hs, ⟨hc, he⟩, -⟩ := hnz
  obtain ⟨hL, hQ⟩ := hF
  let D := c * e * (m + 2 * p + 3)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hc he) hs
  refine ⟨⟨⟨hL.mono fun _ h => K.defined_add_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    Or.inl ⟨⟨hc, he⟩, hs⟩⟩, ?_⟩
  have h1 := K.hasDerivAt_comp (f := fun v => d + e * v) (K.defined_add_one hL.self_of_nhds)
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h2 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2) (K.defined_add_one hQ.self_of_nhds) (quadratic_deriv a b c t)
  rw [K.pow_neg_one]
  convert ((h1.const_mul (g ^ 2)).mul h2).mul_const D⁻¹ using 1
  simp only [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  apply Eq.symm; apply (mul_inv_eq_iff_eq_mul₀ hD).2
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  dsimp [D]
  linear_combination X * Y * eq1 + X * Y * (f + g * t) * eq0

theorem r1213c28Nondeg_holdsF_real : r1213c28Nondeg.HoldsF .real :=
  r1213c28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1213c28Nondeg_holdsF_complex : r1213c28Nondeg.HoldsF .complex :=
  r1213c28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

private theorem rubi1213r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1213r6Nondeg.conditions rubi1213r6Nondeg.body
      rubi1213r6Nondeg.result rubi1213r6Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1213r6Nondeg, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hrel, -, -, hc, hp⟩ := hcs
  have hn := mul_ne_zero (mul_ne_zero two_ne_zero hc) hp
  obtain ⟨hL, hQ⟩ := hF
  refine ⟨⟨hL.mono fun _ h => K.defined_add_neg_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    fun Φ h1 => ⟨⟨⟨hL, hQ.mono fun _ h => K.defined_add_one h⟩, Or.inl ⟨hc, hp⟩⟩, ?_⟩⟩
  have h2 := K.hasDerivAt_comp (f := fun v => d + e * v) hL.self_of_nhds (((hasDerivAt_id' t).const_mul e).const_add d)
  have h3 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2) (K.defined_add_one hQ.self_of_nhds) (quadratic_deriv a b c t)
  let D := P.pow (2 * c * (p + 1)) (-1)
  change HasDerivAt (fun v => g * P.pow (d + e * v) m * P.pow (a + b * v + c * v ^ 2) (p + 1) * D
    + -(e * g * m * D * Φ "I1" v)) _ t
  have hderiv := (((h2.const_mul g).mul h3).mul_const D).add (h1.const_mul (-(e * g * m * D)))
  have hD : 2 * c * (p + 1) * D = 1 := K.mul_pow_neg_one hn
  convert hderiv using 1
  · funext v
    simp only [Pi.mul_apply, Pi.add_apply]

    ring
  simp only [sub_eq_add_neg, add_neg_cancel_right, mul_one]
  generalize P.pow (d + e * t) m = X, P.pow (d + e * t) (m + -1) = X',
    P.pow (a + b * t + c * t ^ 2) p = Y, P.pow (a + b * t + c * t ^ 2) (p + 1) = Y'
  linear_combination -(f + g * t) * X * Y * hD + (p + 1) * D * X * Y * hrel

theorem rubi1213r6Nondeg_holdsF_real : rubi1213r6Nondeg.HoldsF .real :=
  rubi1213r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r6Nondeg_holdsF_complex : rubi1213r6Nondeg.HoldsF .complex :=
  rubi1213r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

private theorem rubi1213r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rubi1213r5Nondeg.conditions rubi1213r5Nondeg.body
      rubi1213r5Nondeg.result := by
  intro env hcs t hF
  simp [rubi1213r5Nondeg, CondF, DefinedF, evalF, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hq, hm, hf, hn⟩ := hcs
  obtain ⟨hL, hQ⟩ := hF
  let D := b * (p + 1) * (e * f + -(d * g))
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hn.1.1 hn.1.2) hn.2
  refine ⟨⟨⟨hL.mono fun _ h => K.defined_add_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    Or.inl hn⟩, ?_⟩
  have h1 := K.hasDerivAt_comp (f := fun v => d + e * v) (K.defined_add_one hL.self_of_nhds)
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h2 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2)
    (K.defined_add_one hQ.self_of_nhds) (quadratic_deriv a b c t)
  rw [K.pow_neg_one]
  convert ((h1.const_mul (-(f * g))).mul h2).mul_const D⁻¹ using 1
  · funext v
    simp only [Pi.mul_apply]
    ring
  simp only [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  apply Eq.symm; apply (mul_inv_eq_iff_eq_mul₀ hD).2
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  dsimp [D]
  have hm' : m + 1 = -2 * (p + 1) := by linear_combination hm
  rw [hm']
  have hc : c ≠ 0 := by
    intro h
    have hb2 : b ^ 2 = 0 := by simpa [h] using hq
    exact (pow_ne_zero 2 hn.1.1) hb2
  have hbf : b * f - 2 * a * g = 0 := by
    apply (mul_eq_zero.mp (show 2 * c * (b * f - 2 * a * g) = 0 by
      linear_combination g * hq + b * hf)).resolve_left (mul_ne_zero two_ne_zero hc)
  linear_combination X * Y * (p + 1) *
    (-(e * f) * hbf + -(d * g * t) * hf)

theorem rubi1213r5Nondeg_holdsF_real : rubi1213r5Nondeg.HoldsF .real :=
  rubi1213r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r5Nondeg_holdsF_complex : rubi1213r5Nondeg.HoldsF .complex :=
  rubi1213r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in

private theorem rubi1213r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1213r7Nondeg.conditions rubi1213r7Nondeg.body
      rubi1213r7Nondeg.result rubi1213r7Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1213r7Nondeg, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hq, hm, -, hh, hp, -⟩ := hcs
  obtain ⟨hL, hQ⟩ := hF
  have hL' := hL.mono fun _ h => K.defined_add_one h
  have hQ' := hQ.mono fun _ h => K.defined_add_one h
  refine ⟨⟨hL', hQ⟩, fun Φ h1 => ⟨⟨⟨⟨hL', hQ'⟩, Or.inl ⟨hp, hh⟩⟩, Or.inl hh⟩, ?_⟩⟩
  let H := 2 * c * d + -(b * e)
  let J := 2 * c * f + -(b * g)
  let R := e * f + -(d * g)
  let D := (p + 1) * H ^ 2
  have hD : D ≠ 0 := mul_ne_zero hp (pow_ne_zero _ hh)
  have h2 := K.hasDerivAt_comp (f := fun v => d + e * v) hL'.self_of_nhds
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h3 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2)
    hQ'.self_of_nhds (quadratic_deriv a b c t)
  simp only [K.pow_neg_one]
  change HasDerivAt (fun v => -(2 * c * R * P.pow (d + e * v) (m + 1) *
    P.pow (a + b * v + c * v ^ 2) (p + 1) * D⁻¹) + J * H⁻¹ * Φ "I1" v) _ t
  convert ((((h2.const_mul (-(2 * c * R))).mul h3).mul_const D⁻¹).add
    (h1.const_mul (J * H⁻¹))) using 1
  · funext v
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  simp only [add_sub_cancel_right, mul_one, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  have hm' : m + 1 = -2 * (p + 1) := by linear_combination hm
  have hshift : 2 * c * ((b + 2 * c * t) * (d + e * t) - 2 * e * (a + b * t + c * t ^ 2)) =
      H * (b + 2 * c * t) := by
    dsimp [H]
    linear_combination e * hq
  rw [hm']
  have hInv : (p + 1) * D⁻¹ * H = H⁻¹ := by
    dsimp [D]
    field_simp [hp, hh]
  calc
    _ = X * Y * H⁻¹ * (J * (d + e * t) - R * (b + 2 * c * t)) := by
      have hi := mul_inv_cancel₀ (show H ≠ 0 from hh)
      apply (mul_left_cancel₀ (show H ≠ 0 from hh))
      have h₁ : J * (d + e * t) - R * (b + 2 * c * t) = H * (f + g * t) := by
        dsimp [J, R, H]
        ring
      rw [h₁]
      linear_combination -X * Y * (f + g * t) * H * hi
    _ = _ := by
      linear_combination X * Y * R * (p + 1) * D⁻¹ * hshift + X * Y * R * (b + 2 * c * t) * hInv

theorem rubi1213r7Nondeg_holdsF_real : rubi1213r7Nondeg.HoldsF .real :=
  rubi1213r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r7Nondeg_holdsF_complex : rubi1213r7Nondeg.HoldsF .complex :=
  rubi1213r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

open OSR.Lp40Algebra (r1213c8)

omit [CharZero 𝕜] in
private theorem r1213c8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    AntiderivRecHoldsF I P "x" r1213c8.conditions r1213c8.body
      r1213c8.result r1213c8.integrals := by
  intro env hcs t hF
  simp [r1213c8, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hrel, hd, hf⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have factor (z : 𝕜) : d * f + e * g * z ^ 2 = (d + e * z) * (f + g * z) := by
    linear_combination -z * hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) m) :
      P.powDefined (d * f + e * g * z ^ 2) m ∧
      P.pow (d * f + e * g * z ^ 2) m = P.pow (d + e * z) m * P.pow (f + g * z) m := by
    rw [factor]
    by_cases hi : ∃ j : ℤ, m = j
    · obtain ⟨j, rfl⟩ := hi
      have h₁₀ := K.ne_zero _ _ h₁
      have h₂₀ := K.ne_zero _ _ h₂
      have h₀ := mul_ne_zero h₁₀ h₂₀
      exact ⟨K.int_defined _ j h₀, by rw [K.pow_int _ j, K.pow_int _ j, K.pow_int _ j, mul_zpow]⟩
    · have hi' : ¬∃ j, I.toInt? m = some j := fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact combine d e f g m z (hd.resolve_left hi') (hf.resolve_left hi') hrel h₁ h₂
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).1
  rwa [(step t hL.self_of_nhds hM.self_of_nhds).2] at h

theorem r1213c8_holdsF_real : r1213c8.HoldsF .real := by
  apply r1213c8_holdsF Interp.real PowerExt.real PowerCalc.real
  intro d e f g m z hd hf hrel h₁ h₂
  rcases h₁ with h₁ | ⟨hn₁, j, rfl⟩
  · rcases h₂ with h₂ | ⟨hn₂, j, rfl⟩
    · exact ⟨Or.inl (mul_pos h₁ h₂), Real.mul_rpow h₁.le h₂.le⟩
    · exact ⟨Or.inr ⟨mul_ne_zero h₁.ne' hn₂, j, rfl⟩, by simp [PowerExt.real, Real.rpow_intCast, mul_zpow]⟩
  · exact ⟨Or.inr ⟨mul_ne_zero hn₁ (PowerCalc.real.ne_zero _ _ h₂), j, rfl⟩,
      by simp [PowerExt.real, Real.rpow_intCast, mul_zpow]⟩

/-- Off the cut, opposite imaginary signs prevent a wrap in the sum of arguments. -/
private theorem opposite_args (x y : ℂ) (hx : x ∈ Complex.slitPlane) (hy : y ∈ Complex.slitPlane)
    (him : x.im * y.im ≤ 0) : x.arg + y.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
  have xpos := Complex.neg_pi_lt_arg x
  have ypos := Complex.neg_pi_lt_arg y
  have xlt := lt_of_le_of_ne (Complex.arg_le_pi x) (Complex.slitPlane_arg_ne_pi hx)
  have ylt := lt_of_le_of_ne (Complex.arg_le_pi y) (Complex.slitPlane_arg_ne_pi hy)
  have sign (w : ℂ) (hw : w ∈ Complex.slitPlane) (hi : w.im ≤ 0) : w.arg ≤ 0 := by
    rcases hi.lt_or_eq with h | h
    · exact (Complex.arg_neg_iff.mpr h).le
    · have hr : 0 < w.re := (Complex.mem_slitPlane_iff.mp hw).resolve_right (not_not_intro h)
      exact (Complex.arg_eq_zero_iff.mpr ⟨hr.le, h⟩).le
  rcases le_total 0 x.im with h | h
  · rcases h.eq_or_lt with h | h
    · have hz := sign x hx h.ge
      exact ⟨by linarith [Complex.arg_nonneg_iff.mpr h.le], by linarith⟩
    · have hy' := sign y hy (nonpos_of_mul_nonpos_right him h)
      exact ⟨by linarith [Complex.arg_nonneg_iff.mpr h.le], by linarith⟩
  · rcases h.lt_or_eq with h | h
    · have hy' := Complex.arg_nonneg_iff.mpr (nonneg_of_mul_nonpos_right him h)
      exact ⟨by linarith, by linarith [sign x hx h.le]⟩
    · have hz := sign x hx h.le
      exact ⟨by linarith [Complex.arg_nonneg_iff.mpr h.ge], by linarith⟩

theorem r1213c8_holdsF_complex : r1213c8.HoldsF .complex := by
  apply r1213c8_holdsF Interp.complex PowerExt.complex PowerCalc.complex
  intro d e f g m z hd hf hrel h₁ h₂
  by_cases hi : ∃ j : ℤ, m = j
  · obtain ⟨j, rfl⟩ := hi
    refine ⟨Or.inr ⟨mul_ne_zero (PowerCalc.complex.ne_zero _ _ h₁)
      (PowerCalc.complex.ne_zero _ _ h₂), j, rfl⟩, ?_⟩
    simp [PowerExt.complex, Complex.cpow_intCast, mul_zpow]
  have hx := h₁.resolve_right (fun h => hi h.2)
  have hy := h₂.resolve_right (fun h => hi h.2)
  change (0 : ℂ).im = 0 ∧ d.im = 0 ∧ (0 : ℂ).re < d.re at hd
  change (0 : ℂ).im = 0 ∧ f.im = 0 ∧ (0 : ℂ).re < f.re at hf
  obtain ⟨-, hdi, hdr⟩ := hd
  obtain ⟨-, hfi, hfr⟩ := hf
  have hreal : f * (d + e * z) + d * (f + g * z) = 2 * d * f := by
    linear_combination z * hrel
  have rhs : (2 * d * f).im = 0 := by simp [Complex.mul_im, Complex.mul_re, hdi, hfi]
  have him : f.re * (d + e * z).im + d.re * (f + g * z).im = 0 := by
    have heq := congrArg Complex.im hreal
    rw [rhs, Complex.add_im, Complex.mul_im f, Complex.mul_im d, hdi, hfi,
      zero_mul, zero_mul, add_zero, add_zero] at heq
    exact heq
  have hsign : (d + e * z).im * (f + g * z).im ≤ 0 := by
    have h : 0 < d.re := hdr
    have h' : 0 < f.re := hfr
    have heq : d.re * ((d + e * z).im * (f + g * z).im) = -f.re * (d + e * z).im ^ 2 := by
      linear_combination (d + e * z).im * him
    exact nonpos_of_mul_nonpos_right (by rw [heq, neg_mul]; exact neg_nonpos.mpr (by positivity)) h
  have harg := opposite_args _ _ hx hy hsign
  have harg' : (d + e * z).arg + (f + g * z).arg ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨harg.1, harg.2.le⟩
  refine ⟨Or.inl (Complex.mem_slitPlane_iff_arg.mpr ⟨?_, mul_ne_zero
    (Complex.mem_slitPlane_iff_arg.mp hx).2 (Complex.mem_slitPlane_iff_arg.mp hy).2⟩),
    Complex.mul_cpow harg' _⟩
  rw [(Complex.arg_mul_eq_add_arg_iff (Complex.mem_slitPlane_iff_arg.mp hx).2
    (Complex.mem_slitPlane_iff_arg.mp hy).2).2 harg']
  exact harg.2.ne

open OSR.Lp50Algebra (r1213c2 r1213c66)

private theorem real_add_powers (u m n : ℝ) (hm : PowerExt.real.powDefined u m)
    (hn : PowerExt.real.powDefined u n) : PowerExt.real.powDefined u (m + n) ∧
    PowerExt.real.pow u (m + n) = PowerExt.real.pow u m * PowerExt.real.pow u n := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, Real.rpow_add hu m n⟩
  obtain ⟨h0, j, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, k, rfl⟩ := hn.resolve_left hu
  exact ⟨Or.inr ⟨h0, j + k, by push_cast; rfl⟩,
    by rw [← Int.cast_add, PowerCalc.real.pow_int, PowerCalc.real.pow_int, PowerCalc.real.pow_int, zpow_add₀ h0]⟩

private theorem complex_add_powers (u m n : ℂ) (hm : PowerExt.complex.powDefined u m)
    (hn : PowerExt.complex.powDefined u n) : PowerExt.complex.powDefined u (m + n) ∧
    PowerExt.complex.pow u (m + n) = PowerExt.complex.pow u m * PowerExt.complex.pow u n := by
  refine ⟨?_, Complex.cpow_add _ _ (PowerCalc.complex.ne_zero _ _ hm)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, j, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, k, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, j + k, by push_cast; rfl⟩

omit [CharZero 𝕜] in
private theorem r1213c2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (scale : ∀ r u m : 𝕜, I.lt 0 r → P.powDefined (r * u) m →
      r ≠ 0 ∧ P.powDefined r m ∧ P.powDefined u m ∧ P.pow (r * u) m = P.pow r m * P.pow u m)
    (combine : ∀ u m n : 𝕜, P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n) ∧ P.pow u (m + n) = P.pow u m * P.pow u n) :
    AntiderivRecHoldsF I P "x" r1213c2.conditions r1213c2.body
      r1213c2.result r1213c2.integrals := by
  intro env hcs t hF
  simp [r1213c2, CondF, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hrel, hg, hr⟩ := hcs
  have hg0 := K.ne_of_closed_neg_one hg
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  let r := e * g⁻¹
  have factor (z : 𝕜) : d + e * z = r * (f + g * z) := by
    dsimp [r]
    field_simp
    linear_combination -hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) n) :
      P.powDefined r m ∧ P.powDefined (f + g * z) (m + n) ∧
      P.pow (d + e * z) m * P.pow (f + g * z) n = P.pow r m * P.pow (f + g * z) (m + n) := by
    rw [factor] at h₁ ⊢
    obtain ⟨-, hR, hM', hpow⟩ := scale r (f + g * z) m hr h₁
    obtain ⟨hh, hsum⟩ := combine (f + g * z) m n hM' h₂
    exact ⟨hR, hh, by rw [hpow, hsum, mul_assoc]⟩
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).2.1
  obtain ⟨hR, -, heq⟩ := step t hL.self_of_nhds hM.self_of_nhds
  refine ⟨⟨hg, hR⟩, ?_⟩
  rw [heq, mul_assoc]
  exact h.const_mul (P.pow r m)

theorem r1213c2_holdsF_real : r1213c2.HoldsF .real := by
  apply r1213c2_holdsF Interp.real PowerExt.real PowerCalc.real _ real_add_powers
  intro r u m hr hm
  change 0 < r at hr
  refine ⟨hr.ne', Or.inl hr, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have hu := pos_of_mul_pos_right h hr.le
    exact ⟨Or.inl hu, Real.mul_rpow hr.le hu.le⟩
  · exact ⟨Or.inr ⟨right_ne_zero_of_mul h, j, rfl⟩,
      by simp [PowerExt.real, Real.rpow_intCast, mul_zpow]⟩

theorem r1213c2_holdsF_complex : r1213c2.HoldsF .complex := by
  apply r1213c2_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ complex_add_powers
  intro r u m hr hm
  change (0 : ℂ).im = 0 ∧ r.im = 0 ∧ (0 : ℂ).re < r.re at hr
  obtain ⟨-, hi, hp⟩ := hr
  have hr' : r = (r.re : ℂ) := Complex.ext rfl (by simpa using hi)
  have hs : r ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hp)
  have h0 := PowerCalc.complex.ne_zero _ _ hm
  have hu := right_ne_zero_of_mul h0
  refine ⟨left_ne_zero_of_mul h0, Or.inl hs, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have harg : (r * u).arg = u.arg := by rw [hr', Complex.arg_real_mul _ hp]
    have hu' : u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
      ⟨harg ▸ Complex.slitPlane_arg_ne_pi h, hu⟩
    refine ⟨Or.inl hu', Complex.mul_cpow ?_ _⟩
    rw [show r.arg = 0 from Complex.arg_eq_zero_iff.mpr ⟨hp.le, hi⟩, zero_add]
    exact u.arg_mem_Ioc
  · exact ⟨Or.inr ⟨hu, j, rfl⟩, by simp [PowerExt.complex, Complex.cpow_intCast, mul_zpow]⟩

/-- For a noninteger exponent, a positive quadratic forces both linear factors
to be positive: their positive intercepts and opposite slopes exclude two negative factors. -/
theorem r1213c66_holdsF_real : r1213c66.HoldsF .real := by
  let K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" r1213c66.conditions r1213c66.body
    r1213c66.result r1213c66.integrals
  intro env hcs t hF
  simp [r1213c66, CondF, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hrel, ha, hd, hc⟩ := hcs
  change 0 < a at ha
  change 0 < d at hd
  change c < 0 at hc
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have hd0 : d ≠ 0 := ne_of_gt hd
  have he0 : e ≠ 0 := by
    intro hz
    have h : c * d ^ 2 = 0 := by simpa [hz] using hrel
    exact (mul_ne_zero (ne_of_lt hc) (pow_ne_zero _ hd0)) h
  have factor (z : ℝ) : (d + e * z) * (a * d⁻¹ + c * e⁻¹ * z) = a + b * z + c * z ^ 2 := by
    field_simp
    linear_combination z * hrel
  have step (z : ℝ) (h₁ : PowerExt.real.powDefined (d + e * z) m)
      (h₂ : PowerExt.real.powDefined (a + b * z + c * z ^ 2) p) :
      PowerExt.real.powDefined (d + e * z) (m + p) ∧
      PowerExt.real.powDefined (a * d⁻¹ + c * e⁻¹ * z) p ∧
      PowerExt.real.pow (d + e * z) (m + p) * PowerExt.real.pow (a * d⁻¹ + c * e⁻¹ * z) p =
        PowerExt.real.pow (d + e * z) m * PowerExt.real.pow (a + b * z + c * z ^ 2) p := by
    rw [← factor] at h₂ ⊢
    generalize hU : d + e * z = U, hV : a * d⁻¹ + c * e⁻¹ * z = V at h₁ h₂ ⊢
    have hUV : U * V ≠ 0 := K.ne_zero _ _ h₂
    have hpow : PowerExt.real.powDefined U p ∧ PowerExt.real.powDefined V p ∧
        PowerExt.real.pow (U * V) p = PowerExt.real.pow U p * PowerExt.real.pow V p := by
      rcases h₂ with hpos | ⟨-, j, rfl⟩
      · have hUpos : 0 < U := by
          by_contra! hUneg
          have hex : e * z ≤ -d := by linarith
          have hratio : c / e ^ 2 < 0 := div_neg_of_neg_of_pos hc (sq_pos_of_ne_zero he0)
          have hR : c * e⁻¹ * z = (c / e ^ 2) * (e * z) := by field_simp
          have hapos : 0 < a * d⁻¹ := mul_pos ha (inv_pos.mpr hd)
          have hVpos : 0 < V := by
            rw [← hV, hR]
            exact add_pos hapos (mul_pos_of_neg_of_neg hratio (lt_of_le_of_lt hex (by linarith)))
          exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hUneg hVpos.le)) hpos
        have hVpos := pos_of_mul_pos_right hpos hUpos.le
        exact ⟨Or.inl hUpos, Or.inl hVpos, Real.mul_rpow hUpos.le hVpos.le⟩
      · exact ⟨K.int_defined _ j (left_ne_zero_of_mul hUV), K.int_defined _ j (right_ne_zero_of_mul hUV),
          by simp [PowerExt.real, Real.rpow_intCast, mul_zpow]⟩
    obtain ⟨hUp, hVp, hprod⟩ := hpow
    obtain ⟨hs, hsum⟩ := real_add_powers U m p h₁ hUp
    exact ⟨hs, hVp, by rw [hprod, hsum, mul_assoc]⟩
  refine ⟨⟨⟨?_, hM⟩, ⟨⟨Or.inl hd0, Or.inl he0⟩, ?_⟩⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hQ] with z h₁ h₂
    exact (step z h₁ h₂).1
  · filter_upwards [hL, hQ] with z h₁ h₂
    exact (step z h₁ h₂).2.1
  have heq := (step t hL.self_of_nhds hQ.self_of_nhds).2.2
  convert h using 1
  linear_combination -PowerExt.real.pow (f + g * t) n * heq

end OSR.Rubi.Section1_2_1_3
