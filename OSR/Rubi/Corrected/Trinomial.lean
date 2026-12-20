module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section1_2_4_2

@[expose] public section

/-!
# Corrected form of Rubi 1.2.4.2 #7

A corrected variant (V1-R-005g) of a stated rule: it keeps the parent's pattern, legacy
identifier and conditions and adds the conditions its result needs; the parent stays stated.
-/

namespace OSR.Rubi.Corrected

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR.Rubi.Section1_2_4_2

/-- RUBI 1.2.4.2 #7 with `q = n - 1`, which its result assumes (the two rules before it state
it), and `c ≠ 0`, the denominator of its result. -/
def r7c : CRule := { rubi1242r7 with
  id := rubi1242r7.id ++ "_corrected"
  provenance := { rubi1242r7.provenance with method := .derived }
  conditions := rubi1242r7.conditions ++
    [.eq (.var "q") (.app2 .add (.var "n") (.int (-1))), .ne (.var "c") (.int 0)] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

set_option maxHeartbeats 2000000 in
theorem r7c_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" r7c.conditions r7c.body r7c.result r7c.integrals := by
  intro env hcs t hF
  simp [r7c, rubi1242r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p,
    env "q" = q, env "r" = r at *
  obtain ⟨hr, -, hp, -, ⟨kn, hkn⟩, -, -, -, -, hm, hq, hc⟩ := hcs
  have hn : n = (kn : 𝕜) := (I.toInt?_eq _ _).1 hkn
  subst hq
  have hr' : r = n + 1 := by rw [hr]; ring
  subst hr' hn
  obtain ⟨hFm, ⟨⟨hFq, hFn⟩, hFr⟩, hFT⟩ := hF
  have ht : t ≠ 0 := K.ne_zero _ _ hFm.self_of_nhds
  have hp1 : p + 1 ≠ 0 := by
    intro h
    exact hp (-1) ((I.toInt?_eq _ _).2 (by push_cast; linear_combination h))
  refine ⟨⟨hFm.mono fun v hv => K.defined_add_neg_one hv, ⟨⟨hFq, hFn⟩, hFr⟩, hFT⟩, fun Φ hΦ => ?_⟩
  have hXd : ∀ {v}, P.powDefined v m → P.powDefined v (m + -(kn : 𝕜)) := fun hv =>
    K.defined_of_eq (-kn) hv (by push_cast; ring)
  refine ⟨⟨⟨⟨hFm.mono fun v hv => hXd hv, ⟨⟨hFq, hFn⟩, hFr⟩, hFT.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨hc, hp1⟩⟩, Or.inl hc⟩, ?_⟩
  have hpi : ∀ v (j : ℤ) (u : 𝕜), u = (j : 𝕜) → P.pow v u = v ^ j := fun v j u h => h ▸ K.pow_int v j
  have e1 : ∀ v, P.pow v ((kn : 𝕜) + -1) = v ^ (kn - 1) := fun v => hpi v _ _ (by push_cast; ring)
  have e2 : ∀ v, P.pow v (kn : 𝕜) = v ^ kn := fun v => hpi v _ _ rfl
  have e3 : ∀ v, P.pow v ((kn : 𝕜) + 1) = v ^ (kn + 1) := fun v => hpi v _ _ (by push_cast; ring)
  simp only [e1, e2, e3] at hFT hΦ ⊢
  set T : 𝕜 → 𝕜 := fun v => a * v ^ (kn - 1) + b * v ^ kn + c * v ^ (kn + 1) with hT
  have hTd : HasDerivAt T (a * (((kn - 1 : ℤ) : 𝕜) * t ^ (kn - 1 - 1)) + b * ((kn : 𝕜) * t ^ (kn - 1)) +
      c * (((kn + 1 : ℤ) : 𝕜) * t ^ (kn + 1 - 1))) t :=
    (((hasDerivAt_zpow (kn - 1) t (Or.inl ht)).const_mul a).add
      ((hasDerivAt_zpow kn t (Or.inl ht)).const_mul b)).add
      ((hasDerivAt_zpow (kn + 1) t (Or.inl ht)).const_mul c)
  have hQd : P.powDefined (T t) (p + 1) := K.defined_add_one hFT.self_of_nhds
  have hT0 : T t ≠ 0 := K.ne_zero _ _ hFT.self_of_nhds
  have dX := K.hasDerivAt_var (hXd hFm.self_of_nhds)
  have dQ := K.hasDerivAt_comp' (f := T) hQd hTd
  have := ((dX.mul dQ).mul_const (P.pow (2 * c * (p + 1)) (-1))).add
    ((hΦ.const_mul (b * P.pow (2 * c) (-1))).neg)
  convert this using 1
  simp only [hT] at hT0 ⊢
  rw [K.pow_eq (-kn) ht (show m + -(kn : 𝕜) = m + ((-kn : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) ht (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_add_one p hT0, K.pow_neg_one, K.pow_neg_one]
  generalize P.pow t m = Pm
  generalize P.pow (a * t ^ (kn - 1) + b * t ^ kn + c * t ^ (kn + 1)) p = PT
  rw [show kn - 1 - 1 = kn - 2 by ring, show kn + 1 - 1 = kn by ring, zpow_sub_one₀ ht,
    zpow_add_one₀ ht, zpow_sub₀ ht kn 2, zpow_neg] at *
  have hy : t ^ kn ≠ 0 := zpow_ne_zero kn ht
  generalize t ^ kn = y at *
  have hm' : m = 1 - p * ((kn : 𝕜) - 1) := by linear_combination hm
  subst hm'
  have hTe : a * (y * t⁻¹) + b * y + c * (y * t) = y * t⁻¹ * (t * b + t ^ 2 * c + a) := by
    field_simp; ring
  have hT1 : t * b + t ^ 2 * c + a ≠ 0 := by
    intro h
    apply hT0
    rw [hTe, h, mul_zero]
  rw [hTe]
  generalize hS : t * b + t ^ 2 * c + a = S at *
  obtain rfl : a = S - t * b - t ^ 2 * c := by linear_combination hS
  push_cast
  field_simp
  ring

end

theorem r7c_real : r7c.HoldsF .real := r7c_holds Interp.real PowerExt.real PowerCalc.real
theorem r7c_complex : r7c.HoldsF .complex := r7c_holds Interp.complex PowerExt.complex PowerCalc.complex


end OSR.Rubi.Corrected
