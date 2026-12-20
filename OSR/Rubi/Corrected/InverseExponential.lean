module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section5_3_6
public import OSR.Rubi.Stated.Section7_3_6

@[expose] public section

/-!
# Corrected forms of Rubi's exponentials of inverse (hyperbolic) tangents

Corrected variants (V1-R-005g) of stated rules of Rubi 7.3.3 (release section 7.3.6) and
5.3.6. Each rule pulls the factor `(c + d x + e x^2)^p` out of the integral as
`(c + d x + e x^2)^p / R^p` with a quadratic `R` that the conditions make a constant
multiple of `c + d x + e x^2`; the coefficient is then locally constant
(`hasDerivAt_ratio_mul`). The corrections restore the residual's argument `a + b x`
and, for `arccoth` and `arctan`, choose the sign of `R` that keeps `R^p` defined wherever
the integrand is.
-/

namespace OSR.Rubi.Corrected

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR.Rubi.Section5_3_6 OSR.Rubi.Section7_3_6


theorem powDefined_of_pos_mul_real (κ u q : ℝ) (hκ : Interp.real.lt (-κ) 0 ∨ κ = 0)
    (h : PowerExt.real.powDefined (κ * u) q) : PowerExt.real.powDefined u q := by
  change 0 < κ * u ∨ (κ * u ≠ 0 ∧ ∃ k : ℤ, q = k) at h
  change 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, q = k)
  change -κ < 0 ∨ κ = 0 at hκ
  rcases h with h | ⟨h0, hk⟩
  · rcases hκ with hκ | rfl
    · exact Or.inl (pos_of_mul_pos_right h (by linarith))
    · simp at h
  · exact Or.inr ⟨right_ne_zero_of_mul h0, hk⟩

theorem powDefined_of_pos_mul_complex (κ u q : ℂ) (hκ : Interp.complex.lt (-κ) 0 ∨ κ = 0)
    (h : PowerExt.complex.powDefined (κ * u) q) : PowerExt.complex.powDefined u q := by
  change κ * u ∈ Complex.slitPlane ∨ (κ * u ≠ 0 ∧ ∃ k : ℤ, q = k) at h
  change u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, q = k)
  change ((-κ).im = 0 ∧ (0 : ℂ).im = 0 ∧ (-κ).re < (0 : ℂ).re) ∨ κ = 0 at hκ
  rcases h with h | ⟨h0, hk⟩
  · rcases hκ with ⟨him, -, hre⟩ | rfl
    · left
      simp only [Complex.neg_im, neg_eq_zero, Complex.neg_re, Complex.zero_re, Left.neg_neg_iff] at him hre
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simp only [Complex.mul_re, Complex.mul_im, him, zero_mul, sub_zero, add_zero] at h
      rcases h with h | h
      · exact Or.inl (pos_of_mul_pos_right h hre.le)
      · exact Or.inr (right_ne_zero_of_mul h)
    · simp at h
  · exact Or.inr ⟨right_ne_zero_of_mul h0, hk⟩

theorem pow_ne_zero_real (u q : ℝ) (h : PowerExt.real.powDefined u q) : PowerExt.real.pow u q ≠ 0 := by
  change 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, q = k) at h
  change u ^ q ≠ 0
  rcases h with h | ⟨h0, k, rfl⟩
  · exact (Real.rpow_pos_of_pos h q).ne'
  · rw [Real.rpow_intCast]; exact zpow_ne_zero k h0

theorem pow_ne_zero_complex (u q : ℂ) (h : PowerExt.complex.powDefined u q) :
    PowerExt.complex.pow u q ≠ 0 := by
  have hu : u ≠ 0 := by
    rcases (h : u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, q = k)) with h | h
    · exact Complex.slitPlane_ne_zero h
    · exact h.1
  show u ^ q ≠ 0
  rw [Complex.cpow_def_of_ne_zero hu]
  exact Complex.exp_ne_zero _

theorem slitPlane_mul_two_sub {w : ℂ} (h1 : w ∈ Complex.slitPlane) (h2 : 2 - w ∈ Complex.slitPlane) :
    w * (2 - w) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at *
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at *
  norm_num at *
  by_cases him : w.im = 0
  · left
    rw [him] at h1 h2 ⊢
    simp at h1 h2
    nlinarith
  · by_cases hre : w.re = 1
    · left; rw [hre]; nlinarith [sq_pos_of_ne_zero him]
    · right
      intro h
      apply hre
      have : w.im * (2 * (1 - w.re)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h him
      · linarith

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- If `B = κ R`, the coefficient `B^p / R^p` is locally constant, so
`(B^p / R^p) Φ` is an antiderivative of `u B^p E` when `Φ` is one of `u R^p E`. -/
theorem hasDerivAt_ratio_mul {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {B R Φ : 𝕜 → 𝕜}
    {R' κ p t u E : 𝕜} (hB : ∀ v, B v = κ * R v) (hRd : HasDerivAt R R' t)
    (hB0 : P.powDefined (B t) p) (hR0 : P.powDefined (R t) p) (hPR : P.pow (R t) p ≠ 0)
    (hΦ : HasDerivAt Φ (u * P.pow (R t) p * E) t) :
    HasDerivAt (fun v => P.pow (B v) p * (P.pow (R v) p)⁻¹ * Φ v) (u * P.pow (B t) p * E) t := by
  have hBf : B = fun v => κ * R v := funext hB
  have hBd : HasDerivAt B (κ * R') t := hBf ▸ hRd.const_mul κ
  have hBn := K.ne_zero _ _ hB0
  have hRn := K.ne_zero _ _ hR0
  have hκ : κ ≠ 0 := by intro h; apply hBn; rw [hB, h, zero_mul]
  have dB := K.hasDerivAt_comp' (f := B) hB0 hBd
  have dR := K.hasDerivAt_comp' (f := R) hR0 hRd
  convert (dB.mul (dR.inv hPR)).mul hΦ using 1
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [hB t] at hBn ⊢
  generalize P.pow (κ * R t) p = Pb at *
  generalize P.pow (R t) p = Pr at *
  have hRn' : R t ≠ 0 := right_ne_zero_of_mul hBn
  field_simp
  ring

/-- RUBI 7.3.3 #43 with the residual's `artanh(a + b x)` that Rubi's text writes as
`ArcTanh[a*x]`, and `b ≠ 0`, which Rubi's pattern `a_ + b_.*x_` implies. -/
def r43c : CRule := { rubi733r43 with
  id := rubi733r43.id ++ "_corrected"
  provenance := { rubi733r43.provenance with method := .derived }
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1)
    (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul
    (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1))
    (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n")
    (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  conditions := rubi733r43.conditions ++ [.ne (.var "b") (.int 0)] }

set_option maxHeartbeats 2000000 in
theorem r43c_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hQ : ∀ z q, I.fnDefined .arctanh z → P.powDefined (1 - z ^ 2) q)
    (hne : ∀ u q, P.powDefined u q → P.pow u q ≠ 0) :
    AntiderivRecHoldsF I P "x" r43c.conditions r43c.body r43c.result r43c.integrals := by
  intro env hcs t hF
  simp [r43c, rubi733r43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  obtain ⟨hbd, hbc, -, -, hb⟩ := hcs
  simp only [K.pow_two] at hbc hF ⊢
  have hQv : ∀ v, 1 + -a ^ 2 + -(2 * a * b * v) + -(b ^ 2 * v ^ 2) = 1 - (a + b * v) ^ 2 := by
    intro v; ring
  have hBv : ∀ v, c + d * v + e * v ^ 2 = -e / b ^ 2 * (1 + -a ^ 2 + -(2 * a * b * v) + -(b ^ 2 * v ^ 2)) := by
    intro v; field_simp; linear_combination hbc + (b * v) * hbd
  obtain ⟨hFB, hFA⟩ := hF
  have hR : ∀ᶠ v in 𝓝 t, P.powDefined (1 + -a ^ 2 + -(2 * a * b * v) + -(b ^ 2 * v ^ 2)) p :=
    hFA.mono fun v hv => by rw [hQv]; exact hQ _ _ hv
  refine ⟨⟨hR, hFA⟩, fun Φ hΦ => ⟨⟨hFB, hR, hR.mono fun v hv => Or.inl (hne _ _ hv)⟩, ?_⟩⟩
  have hB0 := hFB.self_of_nhds
  have hQ0 := hR.self_of_nhds
  have hPq := hne _ _ hQ0
  have hBn := K.ne_zero _ _ hB0
  have hQn := K.ne_zero _ _ hQ0
  have hBd : HasDerivAt (fun v => c + d * v + e * v ^ 2) (d + e * (2 * t)) t := by
    have := ((hasDerivAt_id t).const_mul d).const_add c |>.add ((hasDerivAt_pow 2 t).const_mul e)
    convert this using 1 <;> first | rfl | simp
  have hQd : HasDerivAt (fun v => 1 + -a ^ 2 + -(2 * a * b * v) + -(b ^ 2 * v ^ 2))
      (-(2 * a * b) + -(b ^ 2 * (2 * t))) t := by
    have := ((((hasDerivAt_id t).const_mul (2 * a * b)).neg).const_add (1 + -a ^ 2)).add
      (((hasDerivAt_pow 2 t).const_mul (b ^ 2)).neg)
    convert this using 1 <;> first | rfl | simp
  have dB := K.hasDerivAt_comp' (f := fun v => c + d * v + e * v ^ 2) hB0 hBd
  have dQ := K.hasDerivAt_comp' (f := fun v => 1 + -a ^ 2 + -(2 * a * b * v) + -(b ^ 2 * v ^ 2)) hQ0 hQd
  simp only [K.pow_neg_one]
  have := (dB.mul (dQ.inv hPq)).mul hΦ
  convert this using 1
  simp only [Pi.mul_apply, Pi.inv_apply]
  have hB't : d + e * (2 * t) = -e / b ^ 2 * (-(2 * a * b) + -(b ^ 2 * (2 * t))) := by
    field_simp; linear_combination hbd
  rw [hB't]
  generalize P.pow (c + d * t + e * t ^ 2) p = Pb at *
  generalize P.pow (1 + -a ^ 2 + -(2 * a * b * t) + -(b ^ 2 * t ^ 2)) p = Pq at *
  rw [hBv t] at hBn ⊢
  have he : e ≠ 0 := by rintro rfl; simp at hBn
  generalize 1 + -a ^ 2 + -(2 * a * b * t) + -(b ^ 2 * t ^ 2) = Q at *
  field_simp
  ring

/-- RUBI 7.3.3 #81 with the residual's `arccoth(a + b x)`, written `artanh((a + b x)⁻¹)`,
that Rubi's text writes as `ArcCoth[a*x]`, the factor `(a + b x)^2 - 1` in place of
`1 - (a + b x)^2` (positive on the real domain of `arccoth`), and `b ≠ 0`. -/
def r81c : CRule := { rubi733r81 with
  id := rubi733r81.id ++ "_corrected"
  provenance := { rubi733r81.provenance with method := .derived }
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))))]
  conditions := rubi733r81.conditions ++ [.ne (.var "b") (.int 0)] }

set_option maxHeartbeats 2000000 in
theorem r81c_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hcone : ∀ κ u q, (I.lt (-κ) 0 ∨ κ = 0) → P.powDefined (κ * u) q → P.powDefined u q)
    (hne : ∀ u q, P.powDefined u q → P.pow u q ≠ 0) :
    AntiderivRecHoldsF I P "x" r81c.conditions r81c.body r81c.result r81c.integrals := by
  intro env hcs t hF
  simp [r81c, rubi733r81, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  simp only [K.pow_two] at hcs hF ⊢
  obtain ⟨-, hbd, hbc, -, ⟨hdef, hge⟩, hb⟩ := hcs
  obtain ⟨hFB, hFz, hFA⟩ := hF
  have h1a : 1 + -a ^ 2 ≠ 0 := K.ne_of_closed_neg_one hdef
  rw [K.pow_neg_one] at hge
  have hκ : c * (1 + -a ^ 2)⁻¹ = -(e / b ^ 2) := by
    field_simp
    linear_combination hbc
  have hge' : I.lt (-(e / b ^ 2)) 0 ∨ e / b ^ 2 = 0 := by
    rcases hge with h | h | h
    · left; rwa [hκ] at h
    · right
      have : e * (1 + -a ^ 2) = 0 := by linear_combination hbc - b ^ 2 * h
      rw [(mul_eq_zero.1 this).resolve_right h1a, zero_div]
    · exact absurd h (inv_ne_zero h1a)
  have hBv : ∀ v, c + d * v + e * v ^ 2 =
      e / b ^ 2 * (b ^ 2 * v ^ 2 + (2 * a * b * v + (a ^ 2 + -1))) := by
    intro v
    field_simp
    linear_combination hbc + (b * v) * hbd
  have hR : ∀ᶠ v in 𝓝 t, P.powDefined (b ^ 2 * v ^ 2 + (2 * a * b * v + (a ^ 2 + -1))) p :=
    hFB.mono fun v hv => hcone _ _ _ hge' (by rw [← hBv]; exact hv)
  refine ⟨⟨hR, hFz, hFA⟩, fun Φ hΦ => ⟨⟨hFB, hR, hR.mono fun v hv => Or.inl (hne _ _ hv)⟩, ?_⟩⟩
  simp only [K.pow_neg_one] at hΦ ⊢
  have hRd : HasDerivAt (fun v => b ^ 2 * v ^ 2 + (2 * a * b * v + (a ^ 2 + -1)))
      (b ^ 2 * (2 * t) + 2 * a * b) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (b ^ 2)).add
      (((hasDerivAt_id t).const_mul (2 * a * b)).add_const (a ^ 2 + -1))
    convert this using 1 <;> first | rfl | simp
  exact hasDerivAt_ratio_mul K (B := fun v => c + d * v + e * v ^ 2) hBv hRd hFB.self_of_nhds
    hR.self_of_nhds (hne _ _ hR.self_of_nhds) hΦ

/-- RUBI 5.3.6 #39 with the residual's `arctan(a + b x)` that Rubi's text writes as
`ArcTan[a*x]`, the factor `-(1 + (a + b x)^2)` in place of `1 + (a + b x)^2` (the conditions
make `c + d x + e x^2` a positive multiple of it), and `b ≠ 0`. -/
def r39c : CRule := { rubi536r39 with
  id := rubi536r39.id ++ "_corrected"
  provenance := { rubi536r39.provenance with method := .derived }
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  conditions := rubi536r39.conditions ++ [.ne (.var "b") (.int 0)] }

set_option maxHeartbeats 2000000 in
theorem r39c_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hcone : ∀ κ u q, (I.lt (-κ) 0 ∨ κ = 0) → P.powDefined (κ * u) q → P.powDefined u q)
    (hne : ∀ u q, P.powDefined u q → P.pow u q ≠ 0) :
    AntiderivRecHoldsF I P "x" r39c.conditions r39c.body r39c.result r39c.integrals := by
  intro env hcs t hF
  simp [r39c, rubi536r39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  simp only [K.pow_two] at hcs hF ⊢
  obtain ⟨hbd, hbc, -, ⟨hdef, hge⟩, hb⟩ := hcs
  obtain ⟨hFB, hFA⟩ := hF
  have h1a : 1 + a ^ 2 ≠ 0 := K.ne_of_closed_neg_one hdef
  rw [K.pow_neg_one] at hge
  have hκ : c * (1 + a ^ 2)⁻¹ = -(-(e / b ^ 2)) := by
    rw [neg_neg]
    field_simp
    linear_combination hbc
  have hge' : I.lt (-(-(e / b ^ 2))) 0 ∨ -(e / b ^ 2) = 0 := by
    rcases hge with h | h | h
    · left; rwa [hκ] at h
    · right
      have : e * (1 + a ^ 2) = 0 := by linear_combination -hbc + b ^ 2 * h
      rw [(mul_eq_zero.1 this).resolve_right h1a, zero_div, neg_zero]
    · exact absurd h (inv_ne_zero h1a)
  have hBv : ∀ v, c + d * v + e * v ^ 2 =
      -(e / b ^ 2) * (-(b ^ 2 * v ^ 2) + (-(2 * a * b * v) + (-a ^ 2 + -1))) := by
    intro v
    field_simp
    linear_combination hbc + (b * v) * hbd
  have hR : ∀ᶠ v in 𝓝 t, P.powDefined (-(b ^ 2 * v ^ 2) + (-(2 * a * b * v) + (-a ^ 2 + -1))) p :=
    hFB.mono fun v hv => hcone _ _ _ hge' (by rw [← hBv]; exact hv)
  refine ⟨⟨hR, hFA⟩, fun Φ hΦ => ⟨⟨hFB, hR, hR.mono fun v hv => Or.inl (hne _ _ hv)⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  have hRd : HasDerivAt (fun v => -(b ^ 2 * v ^ 2) + (-(2 * a * b * v) + (-a ^ 2 + -1)))
      (-(b ^ 2 * (2 * t)) + -(2 * a * b)) t := by
    have := (((hasDerivAt_pow 2 t).const_mul (b ^ 2)).neg).add
      ((((hasDerivAt_id t).const_mul (2 * a * b)).neg).add_const (-a ^ 2 + -1))
    convert this using 1 <;> first | rfl | simp
  exact hasDerivAt_ratio_mul K (B := fun v => c + d * v + e * v ^ 2) hBv hRd hFB.self_of_nhds
    hR.self_of_nhds (hne _ _ hR.self_of_nhds) hΦ

end

theorem r43c_complex : r43c.HoldsF .complex :=
  r43c_holds Interp.complex PowerExt.complex PowerCalc.complex
    (fun z _ h => Or.inl (by
      obtain ⟨h1, h2⟩ := (h : (1 + z) ∈ Complex.slitPlane ∧ (1 - z) ∈ Complex.slitPlane)
      have := slitPlane_mul_two_sub h1 (by rwa [show (2 : ℂ) - (1 + z) = 1 - z by ring])
      rwa [show (1 + z) * (2 - (1 + z)) = 1 - z ^ 2 by ring] at this))
    pow_ne_zero_complex

theorem r81c_real : r81c.HoldsF .real :=
  r81c_holds Interp.real PowerExt.real PowerCalc.real powDefined_of_pos_mul_real pow_ne_zero_real
theorem r81c_complex : r81c.HoldsF .complex :=
  r81c_holds Interp.complex PowerExt.complex PowerCalc.complex powDefined_of_pos_mul_complex pow_ne_zero_complex


theorem r39c_complex : r39c.HoldsF .complex :=
  r39c_holds Interp.complex PowerExt.complex PowerCalc.complex powDefined_of_pos_mul_complex pow_ne_zero_complex


end OSR.Rubi.Corrected
