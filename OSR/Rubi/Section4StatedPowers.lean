module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section4_1_0_1
public import OSR.Rubi.Stated.Section4_1_0_2
public import OSR.Rubi.Stated.Section4_1_0_3
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_2_3
public import OSR.Rubi.Stated.Section4_1_3_1
public import OSR.Rubi.Stated.Section4_3_1_2
public import OSR.Rubi.Stated.Section4_3_2_1
public import OSR.Rubi.Stated.Section4_3_2_3
public import OSR.Rubi.Stated.Section4_5_10
public import OSR.Rubi.Stated.Section4_5_1_1
public import OSR.Rubi.Stated.Section4_5_2_1
public import OSR.Rubi.Stated.Section4_5_4_2

@[expose] public section

/-! # RUBI chapter 4: trigonometric functions, rules that move a power between factors

Proofs under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`.

* Integer powers: `a + b csc u` is `(b + a sin u)` times `csc u`, so an integer power of one becomes
  an integer power of the other times a power of the trigonometric factor.
* The same with `a ^ 2 = b ^ 2`, where `(a + b sin u) (c + d sin u)` is a multiple of `cos u ^ 2`.
* Every power, over ℝ: a prefactor such as `(g sin u) ^ p (g csc u) ^ p` is locally constant. -/

namespace OSR.Rubi.Section4StatedPowers

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.2.1 #96: pulling the integer power through. -/
private theorem rubi4121r96_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_1.rubi4121r96.conditions
      Rubi.Section4_1_2_1.rubi4121r96.body Rubi.Section4_1_2_1.rubi4121r96.result
      Rubi.Section4_1_2_1.rubi4121r96.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_1.rubi4121r96, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3] with x s0 h1x h3x
      first
        | exact fc.csc_of _ s0
        | exact h3x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x s0)))
        | exact K.int_defined _ _ (by simp [fc.csc_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.csc_eq, *]))
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize P.pow (c + d * I.fn .csc (e + f * t)) n = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi4121r96_holdsF_real : Rubi.Section4_1_2_1.rubi4121r96.HoldsF .real :=
  rubi4121r96_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4121r96_holdsF_complex : Rubi.Section4_1_2_1.rubi4121r96.HoldsF .complex :=
  rubi4121r96_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.2.1 #97: pulling the integer power through. -/
private theorem rubi4121r97_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_1.rubi4121r97.conditions
      Rubi.Section4_1_2_1.rubi4121r97.body Rubi.Section4_1_2_1.rubi4121r97.result
      Rubi.Section4_1_2_1.rubi4121r97.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_1.rubi4121r97, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.fn .sec (e + f * x) ≠ 0 := by
    intro x c0
    simp [fc.sec_eq, *]
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .sec (e + f * x) = (a + b * I.cos (e + f * x)) * I.fn .sec (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h1, h3] with x c0 h1x h3x
      first
        | exact fc.sec_of _ c0
        | exact h3x
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x c0)))
        | exact K.int_defined _ _ (by simp [fc.sec_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.sec_eq, *]))
  have c0 := hc.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t c0]
  generalize P.pow (c + d * I.fn .sec (e + f * t)) n = W at *
  generalize a + b * I.cos (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi4121r97_holdsF_real : Rubi.Section4_1_2_1.rubi4121r97.HoldsF .real :=
  rubi4121r97_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4121r97_holdsF_complex : Rubi.Section4_1_2_1.rubi4121r97.HoldsF .complex :=
  rubi4121r97_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.2.3 #27: pulling the integer powers through. -/
private theorem rubi4123r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_3.rubi4123r27.conditions
      Rubi.Section4_1_2_3.rubi4123r27.body Rubi.Section4_1_2_3.rubi4123r27.result
      Rubi.Section4_1_2_3.rubi4123r27.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_3.rubi4123r27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d + c * I.sin (e + f * x) = (c + d * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3, h5] with x s0 h1x h3x h5x
      first
        | (exact K.defined_of_eq ((-M0) + (-N0)) h1x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h3x) (z2 x s0)))
        | (rw [e2 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h5x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq ((-M0) + (-N0)) h1t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.sin (e + f * t)) p = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  generalize c + d * I.fn .csc (e + f * t) = B2 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_g]
  field_simp

theorem rubi4123r27_holdsF_real : Rubi.Section4_1_2_3.rubi4123r27.HoldsF .real :=
  rubi4123r27_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4123r27_holdsF_complex : Rubi.Section4_1_2_3.rubi4123r27.HoldsF .complex :=
  rubi4123r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.2.3 #30: pulling the integer powers through. -/
private theorem rubi4123r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_3.rubi4123r30.conditions
      Rubi.Section4_1_2_3.rubi4123r30.body Rubi.Section4_1_2_3.rubi4123r30.result
      Rubi.Section4_1_2_3.rubi4123r30.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_3.rubi4123r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨P0, hi_p⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_p := (I.toInt?_eq _ _).1 hi_p
  subst hi_p
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑P0 : 𝕜) = ((M0 + P0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h2, h4] with x s0 h1x h2x h4x
      first
        | exact fc.csc_of _ s0
        | exact h4x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x s0)))
        | exact K.int_defined _ _ (by simp [fc.csc_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.csc_eq, *]))
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize P.pow (c + d * I.fn .csc (e + f * t)) n = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_add₀ s0]
  field_simp

theorem rubi4123r30_holdsF_real : Rubi.Section4_1_2_3.rubi4123r30.HoldsF .real :=
  rubi4123r30_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4123r30_holdsF_complex : Rubi.Section4_1_2_3.rubi4123r30.HoldsF .complex :=
  rubi4123r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.2.3 #33: pulling the integer powers through. -/
private theorem rubi4123r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_3.rubi4123r33.conditions
      Rubi.Section4_1_2_3.rubi4123r33.body Rubi.Section4_1_2_3.rubi4123r33.result
      Rubi.Section4_1_2_3.rubi4123r33.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_3.rubi4123r33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d + c * I.fn .csc (e + f * x) = (c + d * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h3, h4] with x s0 h2x h3x h4x
      first
        | exact fc.csc_of _ s0
        | (exact K.defined_of_eq ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h3x) (z1 x s0)))
        | (rw [e2 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.fn .csc (e + f * t)) p = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  generalize c + d * I.sin (e + f * t) = B2 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_g]
  field_simp

theorem rubi4123r33_holdsF_real : Rubi.Section4_1_2_3.rubi4123r33.HoldsF .real :=
  rubi4123r33_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4123r33_holdsF_complex : Rubi.Section4_1_2_3.rubi4123r33.HoldsF .complex :=
  rubi4123r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.2.3 #36: pulling the integer powers through. -/
private theorem rubi4123r36_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_3.rubi4123r36.conditions
      Rubi.Section4_1_2_3.rubi4123r36.body Rubi.Section4_1_2_3.rubi4123r36.result
      Rubi.Section4_1_2_3.rubi4123r36.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_3.rubi4123r36, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨N0, hi_n⟩, ⟨P0, hi_p⟩⟩ := hcs
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  have hi_p := (I.toInt?_eq _ _).1 hi_p
  subst hi_p
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d + c * I.sin (e + f * x) = (c + d * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑N0 : 𝕜) + (↑P0 : 𝕜) = ((N0 + P0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h3, h5] with x s0 h2x h3x h5x
      first
        | exact h3x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h5x) (z2 x s0)))
        | exact K.int_defined _ _ (by simp [*])
        | exact Or.inl (zpow_ne_zero _ (by simp [*]))
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize P.pow (a + b * I.sin (e + f * t)) m = W at *
  generalize c + d * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_add₀ s0]
  field_simp

theorem rubi4123r36_holdsF_real : Rubi.Section4_1_2_3.rubi4123r36.HoldsF .real :=
  rubi4123r36_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4123r36_holdsF_complex : Rubi.Section4_1_2_3.rubi4123r36.HoldsF .complex :=
  rubi4123r36_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.3.2.1 #53: pulling the integer power through. -/
private theorem rubi4321r53_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_1.rubi4321r53.conditions
      Rubi.Section4_3_2_1.rubi4321r53.body Rubi.Section4_3_2_1.rubi4321r53.result
      Rubi.Section4_3_2_1.rubi4321r53.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_2_1.rubi4321r53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h4] with x h
    intro h0
    exact K.ne_of_closed_neg_one h (by rw [fc.tan_eq, h0]; simp)
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d * I.fn .cot (e + f * x) = d * (I.tan (e + f * x))⁻¹ := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h5] with x s0 c0 h2x h5x
      first
        | exact fc.cot_of _ s0
        | (rw [e2 x s0 c0]; exact K.defined_of_eq ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.tan (e + f * t))⁻¹) n = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi4321r53_holdsF_real : Rubi.Section4_3_2_1.rubi4321r53.HoldsF .real :=
  rubi4321r53_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4321r53_holdsF_complex : Rubi.Section4_3_2_1.rubi4321r53.HoldsF .complex :=
  rubi4321r53_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.3.2.1 #54: pulling the integer power through. -/
private theorem rubi4321r54_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_1.rubi4321r54.conditions
      Rubi.Section4_3_2_1.rubi4321r54.body Rubi.Section4_3_2_1.rubi4321r54.result
      Rubi.Section4_3_2_1.rubi4321r54.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_2_1.rubi4321r54, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.cot_ne _ h
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h4] with x h
    intro h0
    exact K.ne_of_closed_neg_one h (by rw [fc.cot_eq, h0]; simp)
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.tan (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.tan_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.tan (e + f * x) = (a + b * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d * I.tan (e + f * x) = d * (I.fn .cot (e + f * x))⁻¹ := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h5] with x s0 c0 h2x h5x
      first
        | exact fc.tan_of _ c0
        | (rw [e2 x s0 c0]; exact K.defined_of_eq ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .cot (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .cot (e + f * t) = B1 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi4321r54_holdsF_real : Rubi.Section4_3_2_1.rubi4321r54.HoldsF .real :=
  rubi4321r54_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4321r54_holdsF_complex : Rubi.Section4_3_2_1.rubi4321r54.HoldsF .complex :=
  rubi4321r54_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.3.2.3 #2: pulling the integer powers through. -/
private theorem rubi4323r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_3.rubi4323r2.conditions
      Rubi.Section4_3_2_3.rubi4323r2.body Rubi.Section4_3_2_3.rubi4323r2.result
      Rubi.Section4_3_2_3.rubi4323r2.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_2_3.rubi4323r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.cot_ne _ h
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.tan_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d + c * I.fn .cot (e + f * x) = (c + d * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.cot_of _ s0
        | (exact K.defined_of_eq ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | (rw [e2 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h6x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.fn .cot (e + f * t)) p = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  generalize c + d * I.tan (e + f * t) = B2 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ c0, zpow_add₀ n_g]
  field_simp

theorem rubi4323r2_holdsF_real : Rubi.Section4_3_2_3.rubi4323r2.HoldsF .real :=
  rubi4323r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4323r2_holdsF_complex : Rubi.Section4_3_2_3.rubi4323r2.HoldsF .complex :=
  rubi4323r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.3.2.3 #3: pulling the integer powers through. -/
private theorem rubi4323r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_3.rubi4323r3.conditions
      Rubi.Section4_3_2_3.rubi4323r3.body Rubi.Section4_3_2_3.rubi4323r3.result
      Rubi.Section4_3_2_3.rubi4323r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_2_3.rubi4323r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.cot_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.tan (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.tan_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.tan (e + f * x) = (a + b * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d + c * I.tan (e + f * x) = (c + d * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.tan_of _ c0
        | (exact K.defined_of_eq ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | (rw [e2 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h6x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.tan (e + f * t)) p = W at *
  generalize a + b * I.fn .cot (e + f * t) = B1 at *
  generalize c + d * I.fn .cot (e + f * t) = B2 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ c0, zpow_add₀ n_g]
  field_simp

theorem rubi4323r3_holdsF_real : Rubi.Section4_3_2_3.rubi4323r3.HoldsF .real :=
  rubi4323r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4323r3_holdsF_complex : Rubi.Section4_3_2_3.rubi4323r3.HoldsF .complex :=
  rubi4323r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.3.2.3 #6: pulling the integer powers through. -/
private theorem rubi4323r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_3.rubi4323r6.conditions
      Rubi.Section4_3_2_3.rubi4323r6.body Rubi.Section4_3_2_3.rubi4323r6.result
      Rubi.Section4_3_2_3.rubi4323r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_2_3.rubi4323r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨P0, hi_p⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_p := (I.toInt?_eq _ _).1 hi_p
  subst hi_p
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h5] with x h
    exact fc.cot_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑P0 : 𝕜) = ((M0 + P0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.cot_of _ s0
        | exact h6x
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | exact K.int_defined _ _ (by simp [fc.cot_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.cot_eq, *]))
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0 c0]
  generalize P.pow (c + d * I.fn .cot (e + f * t)) n = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_add₀ s0, zpow_add₀ c0]
  field_simp

theorem rubi4323r6_holdsF_real : Rubi.Section4_3_2_3.rubi4323r6.HoldsF .real :=
  rubi4323r6_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4323r6_holdsF_complex : Rubi.Section4_3_2_3.rubi4323r6.HoldsF .complex :=
  rubi4323r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.2.1 #44: pulling the integer power through. -/
private theorem rubi4521r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_2_1.rubi4521r44.conditions
      Rubi.Section4_5_2_1.rubi4521r44.body Rubi.Section4_5_2_1.rubi4521r44.result
      Rubi.Section4_5_2_1.rubi4521r44.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_2_1.rubi4521r44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 := by
    intro x c0
    exact c0
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.cos (e + f * x) = (a + b * I.fn .sec (e + f * x)) * I.cos (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  have e2 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      d * I.cos (e + f * x) = d * (I.fn .sec (e + f * x))⁻¹ := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h2, h5] with x c0 h2x h5x
      first
        | (rw [e2 x c0]; exact K.defined_of_eq ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t c0]
  rw [e2 t c0]
  rw [K.pow_eq ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .sec (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .sec (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi4521r44_holdsF_real : Rubi.Section4_5_2_1.rubi4521r44.HoldsF .real :=
  rubi4521r44_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4521r44_holdsF_complex : Rubi.Section4_5_2_1.rubi4521r44.HoldsF .complex :=
  rubi4521r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.2.1 #45: pulling the integer power through. -/
private theorem rubi4521r45_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_2_1.rubi4521r45.conditions
      Rubi.Section4_5_2_1.rubi4521r45.body Rubi.Section4_5_2_1.rubi4521r45.result
      Rubi.Section4_5_2_1.rubi4521r45.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_2_1.rubi4521r45, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d * I.sin (e + f * x) = d * (I.fn .csc (e + f * x))⁻¹ := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h5] with x s0 h2x h5x
      first
        | (rw [e2 x s0]; exact K.defined_of_eq ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .csc (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi4521r45_holdsF_real : Rubi.Section4_5_2_1.rubi4521r45.HoldsF .real :=
  rubi4521r45_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4521r45_holdsF_complex : Rubi.Section4_5_2_1.rubi4521r45.HoldsF .complex :=
  rubi4521r45_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.4.2 #41: pulling the integer power through. -/
private theorem rubi4542r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_2.rubi4542r41.conditions
      Rubi.Section4_5_4_2.rubi4542r41.body Rubi.Section4_5_4_2.rubi4542r41.result
      Rubi.Section4_5_4_2.rubi4542r41.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_4_2.rubi4542r41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "String" = String, env "a" = a, env
    "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 := by
    intro x c0
    exact c0
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.cos (e + f * x) = (a + b * I.fn .sec (e + f * x)) * I.cos (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + 2 = ((M0 + 2 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h3.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h2, h3] with x c0 h2x h3x
      first
        | (exact K.defined_of_eq ((-M0) + (-2)) h3x (by push_cast; ring))
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t c0]
  rw [K.pow_eq ((-M0) + (-2)) h3t (show n + (-(↑M0 : 𝕜)) + (-2) = n + (((-M0) + (-2) : ℤ) : 𝕜) by
    push_cast; ring)]
  generalize P.pow (d * I.cos (e + f * t)) n = W at *
  generalize a + b * I.fn .sec (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ c0, zpow_add₀ n_d]
  field_simp
  ring

theorem rubi4542r41_holdsF_real : Rubi.Section4_5_4_2.rubi4542r41.HoldsF .real :=
  rubi4542r41_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4542r41_holdsF_complex : Rubi.Section4_5_4_2.rubi4542r41.HoldsF .complex :=
  rubi4542r41_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.4.2 #42: pulling the integer power through. -/
private theorem rubi4542r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_2.rubi4542r42.conditions
      Rubi.Section4_5_4_2.rubi4542r42.body Rubi.Section4_5_4_2.rubi4542r42.result
      Rubi.Section4_5_4_2.rubi4542r42.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_4_2.rubi4542r42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "String" = String, env "a" = a, env
    "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + 2 = ((M0 + 2 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h3.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h3] with x s0 h2x h3x
      first
        | (exact K.defined_of_eq ((-M0) + (-2)) h3x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [K.pow_eq ((-M0) + (-2)) h3t (show n + (-(↑M0 : 𝕜)) + (-2) = n + (((-M0) + (-2) : ℤ) : 𝕜) by
    push_cast; ring)]
  generalize P.pow (d * I.sin (e + f * t)) n = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_d]
  field_simp
  ring

theorem rubi4542r42_holdsF_real : Rubi.Section4_5_4_2.rubi4542r42.HoldsF .real :=
  rubi4542r42_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4542r42_holdsF_complex : Rubi.Section4_5_4_2.rubi4542r42.HoldsF .complex :=
  rubi4542r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.4.2 #43: pulling the integer power through. -/
private theorem rubi4542r43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_2.rubi4542r43.conditions
      Rubi.Section4_5_4_2.rubi4542r43.body Rubi.Section4_5_4_2.rubi4542r43.result
      Rubi.Section4_5_4_2.rubi4542r43.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_4_2.rubi4542r43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "String" = String, env "a" = a, env "b" = b, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 := by
    intro x c0
    exact c0
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.cos (e + f * x) = (a + b * I.fn .sec (e + f * x)) * I.cos (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + 2 = ((M0 + 2 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h3.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h2, h3] with x c0 h2x h3x
      first
        | (exact K.defined_of_eq ((-M0) + (-2)) h3x (by push_cast; ring))
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t c0]
  rw [K.pow_eq ((-M0) + (-2)) h3t (show n + (-(↑M0 : 𝕜)) + (-2) = n + (((-M0) + (-2) : ℤ) : 𝕜) by
    push_cast; ring)]
  generalize P.pow (d * I.cos (e + f * t)) n = W at *
  generalize a + b * I.fn .sec (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ c0, zpow_add₀ n_d]
  field_simp
  ring

theorem rubi4542r43_holdsF_real : Rubi.Section4_5_4_2.rubi4542r43.HoldsF .real :=
  rubi4542r43_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4542r43_holdsF_complex : Rubi.Section4_5_4_2.rubi4542r43.HoldsF .complex :=
  rubi4542r43_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.4.2 #44: pulling the integer power through. -/
private theorem rubi4542r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_4_2.rubi4542r44.conditions
      Rubi.Section4_5_4_2.rubi4542r44.body Rubi.Section4_5_4_2.rubi4542r44.result
      Rubi.Section4_5_4_2.rubi4542r44.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_4_2.rubi4542r44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "String" = String, env "a" = a, env "b" = b, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + 2 = ((M0 + 2 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h3.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h3] with x s0 h2x h3x
      first
        | (exact K.defined_of_eq ((-M0) + (-2)) h3x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [K.pow_eq ((-M0) + (-2)) h3t (show n + (-(↑M0 : 𝕜)) + (-2) = n + (((-M0) + (-2) : ℤ) : 𝕜) by
    push_cast; ring)]
  generalize P.pow (d * I.sin (e + f * t)) n = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_d]
  field_simp
  ring

theorem rubi4542r44_holdsF_real : Rubi.Section4_5_4_2.rubi4542r44.HoldsF .real :=
  rubi4542r44_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4542r44_holdsF_complex : Rubi.Section4_5_4_2.rubi4542r44.HoldsF .complex :=
  rubi4542r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.10 #12: pulling the integer powers through. -/
private theorem rubi4510r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_10.rubi4510r12.conditions
      Rubi.Section4_5_10.rubi4510r12.body Rubi.Section4_5_10.rubi4510r12.result
      Rubi.Section4_5_10.rubi4510r12.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_10.rubi4510r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨N0, hi_n⟩, -, ⟨M0, hi_m⟩, -⟩ := hcs
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : -(↑N0 : 𝕜) = ((-N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3] with x s0 h1x h3x
      first
        | exact h1x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h3x) (z2 x s0)))
        | (rw [e1 x s0]; exact Or.inl (zpow_ne_zero _ (mul_ne_zero (K.ne_zero _ _ h3x) (z2 x s0))))
        | exact K.int_defined _ _ (by simp [*])
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg]
  field_simp

theorem rubi4510r12_holdsF_real : Rubi.Section4_5_10.rubi4510r12.HoldsF .real :=
  rubi4510r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4510r12_holdsF_complex : Rubi.Section4_5_10.rubi4510r12.HoldsF .complex :=
  rubi4510r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.2.1 #3: `(a + b sin) (c + d sin) = a c cos²`. -/
private theorem rubi4121r3_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_1.rubi4121r3.conditions
      Rubi.Section4_1_2_1.rubi4121r3.body Rubi.Section4_1_2_1.rubi4121r3.result
      Rubi.Section4_1_2_1.rubi4121r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_1.rubi4121r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  obtain ⟨q1, q2, ⟨M, hM⟩, -⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨h1, h2⟩ := hF
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = -(a * c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 + c * q2
  have e1 : ∀ x, (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) = (a * c) * I.cos
    (e + f * x) ^ 2 := by
    intro x
    linear_combination I.sin (e + f * x) ^ 2 * hbd + I.sin (e + f * x) * q1 - a * c * fc.sq
      (e + f * x)
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2] with x h1 h2 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x, h0] at h
    simp at h
  refine ⟨⟨hv.mono fun x h => K.int_defined _ _ h, h2.mono fun x h => K.defined_of_eq (-M) h
    (by push_cast; ring)⟩, fun Φ h => ⟨⟨K.int_defined _ _ ha, K.int_defined _ _ hc⟩, ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t)
  simp only [mul_zpow] at e2
  rw [K.pow_eq (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.sin (e + f * t)) n * e2
    | linear_combination P.pow (c + d * I.sin (e + f * t)) n * e2
    | grind

theorem rubi4121r3_holdsF_real : Rubi.Section4_1_2_1.rubi4121r3.HoldsF .real :=
  rubi4121r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4121r3_holdsF_complex : Rubi.Section4_1_2_1.rubi4121r3.HoldsF .complex :=
  rubi4121r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.3.1 #2: `(a + b sin) (c + d sin) = a c cos²`. -/
private theorem rubi4131r2_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_3_1.rubi4131r2.conditions
      Rubi.Section4_1_3_1.rubi4131r2.body Rubi.Section4_1_3_1.rubi4131r2.result
      Rubi.Section4_1_3_1.rubi4131r2.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_3_1.rubi4131r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨q1, q2, ⟨M, hM⟩, -⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨h1, h2⟩ := hF
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = -(a * c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 + c * q2
  have e1 : ∀ x, (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) = (a * c) * I.cos
    (e + f * x) ^ 2 := by
    intro x
    linear_combination I.sin (e + f * x) ^ 2 * hbd + I.sin (e + f * x) * q1 - a * c * fc.sq
      (e + f * x)
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2] with x h1 h2 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x, h0] at h
    simp at h
  refine ⟨⟨hv.mono fun x h => K.int_defined _ _ h, h2.mono fun x h => K.defined_of_eq (-M) h
    (by push_cast; ring)⟩, fun Φ h => ⟨⟨K.int_defined _ _ ha, K.int_defined _ _ hc⟩, ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t)
  simp only [mul_zpow] at e2
  rw [K.pow_eq (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.sin (e + f * t)) n * (A + B * I.sin (e + f * t)) * e2
    | linear_combination P.pow (c + d * I.sin (e + f * t)) n * (A + B * I.sin (e + f * t)) * e2
    | grind

theorem rubi4131r2_holdsF_real : Rubi.Section4_1_3_1.rubi4131r2.HoldsF .real :=
  rubi4131r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4131r2_holdsF_complex : Rubi.Section4_1_3_1.rubi4131r2.HoldsF .complex :=
  rubi4131r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.3.2.1 #1: `(a + b tan) (c + d tan) = a c sec²`. -/
private theorem rubi4321r1_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_1.rubi4321r1.conditions
      Rubi.Section4_3_2_1.rubi4321r1.body Rubi.Section4_3_2_1.rubi4321r1.result
      Rubi.Section4_3_2_1.rubi4321r1.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_2_1.rubi4321r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  obtain ⟨q1, q2, ⟨M, hM⟩, -⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨⟨h4, h1⟩, -, h2⟩ := hF
  have h3 : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := h4.mono fun x h => fc.tan_ne _ h
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = a * c := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 - c * q2
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x))
    = (a * c) * I.fn .sec (e + f * x) ^ 2 := by
    intro x s0
    have hs := fc.sq (e + f * x)
    rw [fc.tan_eq, fc.sec_eq]
    field_simp
    linear_combination I.sin (e + f * x) ^ 2 * hbd + I.sin (e + f * x) * I.cos (e + f * x) * q1 + a
      * c * hs
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t h3.self_of_nhds, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.fn .sec (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2, h3] with x h1 h2 h3 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x h3, h0] at h
    simp at h
  refine ⟨⟨⟨h3.mono fun x h => fc.sec_of _ h, hv.mono fun x h => K.int_defined _ _ h⟩, h4, h2.mono
    fun x h => K.defined_of_eq (-M) h (by push_cast; ring)⟩, fun Φ h =>
    ⟨⟨K.int_defined _ _ ha, K.int_defined _ _ hc⟩, ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t h3.self_of_nhds)
  simp only [mul_zpow] at e2
  rw [K.pow_eq (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.tan (e + f * t)) n * e2
    | linear_combination P.pow (c + d * I.tan (e + f * t)) n * e2
    | grind

theorem rubi4321r1_holdsF_real : Rubi.Section4_3_2_1.rubi4321r1.HoldsF .real :=
  rubi4321r1_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4321r1_holdsF_complex : Rubi.Section4_3_2_1.rubi4321r1.HoldsF .complex :=
  rubi4321r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.2.1 #2: `(a + b csc) (c + d csc) = -a c cot²`. -/
private theorem rubi4521r2_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_2_1.rubi4521r2.conditions
      Rubi.Section4_5_2_1.rubi4521r2.body Rubi.Section4_5_2_1.rubi4521r2.result
      Rubi.Section4_5_2_1.rubi4521r2.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_2_1.rubi4521r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  obtain ⟨q1, q2, ⟨M, hM⟩, -, -⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨⟨h4, h1⟩, -, h2⟩ := hF
  have h3 : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := h4.mono fun x h => fc.csc_ne _ h
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = -(a * c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 + c * q2
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → (a + b * I.fn .csc (e + f * x)) *
    (c + d * I.fn .csc (e + f * x)) = (-(a * c)) * I.fn .cot (e + f * x) ^ 2 := by
    intro x s0
    have hs := fc.sq (e + f * x)
    rw [fc.cot_eq, fc.csc_eq]
    field_simp
    linear_combination hbd + I.sin (e + f * x) * q1 + a * c * hs
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t h3.self_of_nhds, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.fn .cot (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2, h3] with x h1 h2 h3 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x h3, h0] at h
    simp at h
  refine ⟨⟨⟨h3.mono fun x h => fc.cot_of _ h, hv.mono fun x h => K.int_defined _ _ h⟩, h4, h2.mono
    fun x h => K.defined_of_eq (-M) h (by push_cast; ring)⟩, fun Φ h =>
    ⟨K.int_defined _ _ (neg_ne_zero.2 (mul_ne_zero ha hc)), ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t h3.self_of_nhds)
  simp only [mul_zpow] at e2
  rw [K.pow_eq (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.fn .csc (e + f * t)) n * e2
    | linear_combination P.pow (c + d * I.fn .csc (e + f * t)) n * e2
    | grind

theorem rubi4521r2_holdsF_real : Rubi.Section4_5_2_1.rubi4521r2.HoldsF .real :=
  rubi4521r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4521r2_holdsF_complex : Rubi.Section4_5_2_1.rubi4521r2.HoldsF .complex :=
  rubi4521r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- Over ℝ, a power of `g u⁻¹` is defined whenever the power of `g u` is. -/
private theorem real_def_inv {g u p : ℝ} (h : PowerExt.real.powDefined (g * u) p) :
    PowerExt.real.powDefined (g * u⁻¹) p := by
  have h0 : g * u ≠ 0 := PowerCalc.real.ne_zero _ _ h
  have hu : u ≠ 0 := right_ne_zero_of_mul h0
  rcases h with h | ⟨-, hk⟩
  · refine Or.inl ?_
    have e : g * u⁻¹ = g * u * (u⁻¹) ^ 2 := by field_simp
    rw [e]
    exact mul_pos h (by positivity)
  · exact Or.inr ⟨mul_ne_zero (left_ne_zero_of_mul h0) (inv_ne_zero hu), hk⟩

private theorem real_def_base {u p : ℝ} (h : PowerExt.real.powDefined u p) :
  PowerExt.real.powDefined u⁻¹ p :=
  h.elim (fun h => Or.inl (inv_pos.2 h)) fun ⟨h, hk⟩ => Or.inr ⟨inv_ne_zero h, hk⟩

/-- The product `(g u)^p (h u⁻¹)^p` is locally constant. -/
private theorem real_pair {u : ℝ → ℝ} {u' t g h p : ℝ} (hu : HasDerivAt u u' t)
    (h1 : PowerExt.real.powDefined (g * u t) p) (h2 : PowerExt.real.powDefined (h * (u t)⁻¹) p) :
    HasDerivAt (fun v => PowerExt.real.pow (g * u v) p * PowerExt.real.pow (h * (u v)⁻¹) p) 0 t :=
      by
  have K := PowerCalc.real
  have n1 := K.ne_zero _ _ h1
  have n2 := K.ne_zero _ _ h2
  have u0 : u t ≠ 0 := right_ne_zero_of_mul n1
  have g0 : g ≠ 0 := left_ne_zero_of_mul n1
  have h0 : h ≠ 0 := left_ne_zero_of_mul n2
  refine ((K.hasDerivAt_comp' (f := fun v => g * u v) h1 (hu.const_mul g)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => h * (u v)⁻¹) h2 ((hu.fun_inv u0).const_mul h))).congr_deriv
      ?_
  field_simp
  ring

private theorem const_mul_d {C F : ℝ → ℝ} {t j r : ℝ} (hC : HasDerivAt C 0 t)
    (hF : HasDerivAt F j t) (e : C t * j = r) : HasDerivAt (fun v => C v * F v) r t :=
  (hC.fun_mul hF).congr_deriv (by rw [← e]; ring)

/-- 4.1.0.1 #21: the prefactor `(b cos)ⁿ (b sec)ⁿ` is locally constant. -/
theorem rubi4101r21_holdsF_real : Rubi.Section4_1_0_1.rubi4101r21.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_1_0_1.rubi4101r21.conditions
    Rubi.Section4_1_0_1.rubi4101r21.body Rubi.Section4_1_0_1.rubi4101r21.result
      Rubi.Section4_1_0_1.rubi4101r21.integrals
  intro env hcs t hF
  simp [Rubi.Section4_1_0_1.rubi4101r21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h1, h2, h3⟩ := hF
  simp only [fc.sec_eq] at *
  have h4 : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (b * Interp.real.cos (e + f * x)) n :=
    h3.mono fun x h => by simpa using real_def_inv h
  refine ⟨⟨h1, h4, h4.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h => ⟨⟨h4, h2, h3⟩, ?_⟩⟩
  refine const_mul_d (real_pair (u := fun v => Interp.real.cos (e + f * v))
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h4.self_of_nhds h3.self_of_nhds) h ?_
  have n1 := A.ne_zero _ _ h4.self_of_nhds
  field_simp

/-- 4.1.0.2 #14: the prefactor `(a cot)ᵐ (b tan)ᵐ` is locally constant. -/
theorem rubi4102r14_holdsF_real : Rubi.Section4_1_0_2.rubi4102r14.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_1_0_2.rubi4102r14.conditions
    Rubi.Section4_1_0_2.rubi4102r14.body Rubi.Section4_1_0_2.rubi4102r14.result
      Rubi.Section4_1_0_2.rubi4102r14.integrals
  intro env hcs t hF
  simp [Rubi.Section4_1_0_2.rubi4102r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨hm, hn⟩ := hcs
  have h5 : ∀ᶠ x in 𝓝 t, ∀ p, PowerExt.real.powDefined (b * Interp.real.tan (e + f * x)) p := by
    filter_upwards [h4] with x h p
    refine Or.inl (h.resolve_right ?_)
    rintro ⟨-, k, hk⟩
    exact hn k ((Interp.real.toInt?_eq _ _).2 hk)
  refine ⟨⟨h3, h5.mono fun x h => h _⟩, fun Φ h => ⟨⟨⟨h1, h2⟩, h3, h5.mono fun x h => h _⟩, ?_⟩⟩
  have e1 : ∀ v, Interp.real.fn .cot v = (Interp.real.tan v)⁻¹ := fun v => by
    rw [fc.tan_eq, fc.cot_eq, mul_inv, inv_inv, mul_comm]
  simp only [e1] at *
  have c0 := fc.tan_ne _ h3.self_of_nhds
  have ht : HasDerivAt (fun v => Interp.real.tan (e + f * v))
      ((Interp.real.cos (e + f * t) ^ 2)⁻¹ * f) t := by
    simp only [fc.tan_eq]
    refine ((chain (f := fun v => e + f * v) (fc.sin _)
      (((hasDerivAt_id' t).const_mul f).const_add e)).fun_mul
      ((chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add
      e)).fun_inv c0)).congr_deriv ?_
    have hs := fc.sq (e + f * t)
    field_simp
    linear_combination f * hs
  have hp := real_pair (g := b) (h := a) ht (h5.self_of_nhds m) h2.self_of_nhds
  simp only [mul_comm (PowerExt.real.pow (b * _) m)] at hp
  refine const_mul_d hp h ?_
  have hq := (A.add _ _ _ (h5.self_of_nhds m) (h5.self_of_nhds (n + -m))).2
  rw [show m + (n + -m) = n by ring] at hq
  rw [hq]
  ring

/-- 4.1.0.3 #12: the prefactor is locally constant. -/
theorem rubi4103r12_holdsF_real : Rubi.Section4_1_0_3.rubi4103r12.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_1_0_3.rubi4103r12.conditions
    Rubi.Section4_1_0_3.rubi4103r12.body Rubi.Section4_1_0_3.rubi4103r12.result
      Rubi.Section4_1_0_3.rubi4103r12.integrals
  intro env hcs t hF
  simp [Rubi.Section4_1_0_3.rubi4103r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  simp only [fc.sec_eq, fc.csc_eq] at *
  have h5 : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (a * Interp.real.sin (e + f * x)) m :=
    h2.mono fun x h => by simpa using real_def_inv h
  have h6 : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (b * Interp.real.cos (e + f * x)) n :=
    h4.mono fun x h => by simpa using real_def_inv h
  have ng : ∀ u p : ℝ, PowerExt.real.powDefined u p →
      PowerExt.real.powDefined u (-p) ∧ PowerExt.real.pow u (-p) = (PowerExt.real.pow u p)⁻¹ := by
    intro u p h
    have := A.mul_int u p (-1) h
    simpa using this
  refine ⟨⟨h5.mono fun x h => (ng _ _ h).1, h6.mono fun x h => (ng _ _ h).1⟩,
    fun Φ h => ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ?_⟩⟩
  have p1 := real_pair (u := fun v => Interp.real.sin (e + f * v))
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h5.self_of_nhds h2.self_of_nhds
  have p2 := real_pair (u := fun v => Interp.real.cos (e + f * v))
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h6.self_of_nhds h4.self_of_nhds
  have p3 := (p1.fun_mul p2).congr_deriv (show _ = (0 : ℝ) by ring)
  have ef : (fun v => PowerExt.real.pow (a * (Interp.real.sin (e + f * v))⁻¹) m *
      PowerExt.real.pow (b * (Interp.real.cos (e + f * v))⁻¹) n * PowerExt.real.pow
        (a * Interp.real.sin (e + f * v)) m *
      PowerExt.real.pow (b * Interp.real.cos (e + f * v)) n) = fun v =>
      PowerExt.real.pow (a * Interp.real.sin (e + f * v)) m * PowerExt.real.pow
        (a * (Interp.real.sin (e + f * v))⁻¹) m *
      (PowerExt.real.pow (b * Interp.real.cos (e + f * v)) n *
        PowerExt.real.pow (b * (Interp.real.cos (e + f * v))⁻¹) n) := by
    funext v
    ring
  rw [← ef] at p3
  refine const_mul_d p3 h ?_
  have n1 := A.ne_zero _ _ h5.self_of_nhds
  have n2 := A.ne_zero _ _ h6.self_of_nhds
  rw [(ng _ _ h5.self_of_nhds).2, (ng _ _ h6.self_of_nhds).2]
  field_simp

/-- 4.1.2.3 #28: the prefactor `(g csc)ᵖ (g sin)ᵖ` is locally constant. -/
theorem rubi4123r28_holdsF_real : Rubi.Section4_1_2_3.rubi4123r28.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_1_2_3.rubi4123r28.conditions
    Rubi.Section4_1_2_3.rubi4123r28.body Rubi.Section4_1_2_3.rubi4123r28.result
      Rubi.Section4_1_2_3.rubi4123r28.integrals
  intro env hcs t hF
  simp [Rubi.Section4_1_2_3.rubi4123r28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hd, h1, h2⟩, -, h3⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (g * (Interp.real.sin (e + f * x))⁻¹) p :=
    hd.mono fun x h => real_def_inv h
  refine ⟨⟨⟨⟨h1, h2⟩, h1, h3⟩, ⟨h1, hn⟩, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h =>
    ⟨⟨⟨h1, hn⟩, hd⟩, ?_⟩⟩
  have hp := real_pair (u := fun v => Interp.real.sin (e + f * v))
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hd.self_of_nhds hn.self_of_nhds
  simp only [mul_comm (PowerExt.real.pow (g * Interp.real.sin _) p)] at hp
  refine const_mul_d hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExt.real.pow (g * (Interp.real.sin (e + f * t))⁻¹) p = W at n1 ⊢
  field_simp

/-- 4.1.2.3 #34: the prefactor `(g csc)ᵖ (g sin)ᵖ` is locally constant. -/
theorem rubi4123r34_holdsF_real : Rubi.Section4_1_2_3.rubi4123r34.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_1_2_3.rubi4123r34.conditions
    Rubi.Section4_1_2_3.rubi4123r34.body Rubi.Section4_1_2_3.rubi4123r34.result
      Rubi.Section4_1_2_3.rubi4123r34.integrals
  intro env hcs t hF
  simp [Rubi.Section4_1_2_3.rubi4123r34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨h1, hd⟩, h2⟩, h3⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (g * Interp.real.sin (e + f * x)) p := hd.mono
    fun x h => by simpa using real_def_inv h
  refine ⟨⟨⟨h2, h3⟩, hn, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h =>
    ⟨⟨⟨h1, hd⟩, hn⟩, ?_⟩⟩
  have hp := real_pair (u := fun v => Interp.real.sin (e + f * v))
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hn.self_of_nhds hd.self_of_nhds
  simp only [mul_comm (PowerExt.real.pow (g * Interp.real.sin _) p)] at hp
  refine const_mul_d hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExt.real.pow (g * Interp.real.sin (e + f * t)) p = W at n1 ⊢
  field_simp

/-- 4.3.1.2 #30: the prefactor `(d cos)ᵐ (d sec)ᵐ` is locally constant. -/
theorem rubi4312r30_holdsF_real : Rubi.Section4_3_1_2.rubi4312r30.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_3_1_2.rubi4312r30.conditions
    Rubi.Section4_3_1_2.rubi4312r30.body Rubi.Section4_3_1_2.rubi4312r30.result
      Rubi.Section4_3_1_2.rubi4312r30.integrals
  intro env hcs t hF
  simp [Rubi.Section4_3_1_2.rubi4312r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hd, h1, h2⟩ := hF
  simp only [fc.sec_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (d * (Interp.real.cos (e + f * x))⁻¹) m :=
    hd.mono fun x h => real_def_inv h
  have h3 : ∀ᶠ x in 𝓝 t, Interp.real.fnDefined .sec (e + f * x) :=
    h1.mono fun x h => fc.sec_of _ (fc.tan_ne _ h)
  refine ⟨⟨⟨h1, h2⟩, ⟨h3, hn⟩, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h =>
    ⟨⟨hd, h3, hn⟩, ?_⟩⟩
  have hp := real_pair (u := fun v => Interp.real.cos (e + f * v))
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hd.self_of_nhds hn.self_of_nhds
  refine const_mul_d hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExt.real.pow (d * (Interp.real.cos (e + f * t))⁻¹) m = W at n1 ⊢
  field_simp

/-- 4.5.10 #10: the prefactor `(b sin)ⁿ (b csc)ⁿ` is locally constant. -/
theorem rubi4510r10_holdsF_real : Rubi.Section4_5_10.rubi4510r10.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_5_10.rubi4510r10.conditions
    Rubi.Section4_5_10.rubi4510r10.body Rubi.Section4_5_10.rubi4510r10.result
      Rubi.Section4_5_10.rubi4510r10.integrals
  intro env hcs t hF
  simp [Rubi.Section4_5_10.rubi4510r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h2, h1, hd⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (b * Interp.real.sin (e + f * x)) n := hd.mono
    fun x h => by simpa using real_def_inv h
  refine ⟨⟨h2, hn, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h => ⟨⟨hn, h1, hd⟩, ?_⟩⟩
  have hp := real_pair (u := fun v => Interp.real.sin (e + f * v))
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hn.self_of_nhds hd.self_of_nhds
  refine const_mul_d hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExt.real.pow (b * Interp.real.sin (e + f * t)) n = W at n1 ⊢
  field_simp

/-- 4.5.1.1 #6: the prefactor is locally constant. -/
theorem rubi4511r6_holdsF_real : Rubi.Section4_5_1_1.rubi4511r6.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section4_5_1_1.rubi4511r6.conditions
    Rubi.Section4_5_1_1.rubi4511r6.body Rubi.Section4_5_1_1.rubi4511r6.result
      Rubi.Section4_5_1_1.rubi4511r6.integrals
  intro env hcs t hF
  simp [Rubi.Section4_5_1_1.rubi4511r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h1, h2⟩ := hF
  simp only [fc.csc_eq] at *
  have b0 : b ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h2.self_of_nhds)
  have h3 : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (b⁻¹ * Interp.real.sin (c + d * x)) n :=
    h2.mono fun x h => by
      have h := real_def_base h
      rwa [mul_inv, inv_inv] at h
  simp only [mul_comm (Interp.real.sin _) b⁻¹]
  have h4 : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (b⁻¹ * Interp.real.sin (c + d * x)) (n + -1) :=
    h3.mono fun x h => K.defined_add_neg_one h
  have h5 : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (b * (Interp.real.sin (c + d * x))⁻¹) (n + -1) :=
    h2.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨Or.inl b0, h3⟩, h3.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩,
    fun Φ h => ⟨⟨⟨h1, h5⟩, Or.inl b0, h4⟩, ?_⟩⟩
  have hp := real_pair (u := fun v => Interp.real.sin (c + d * v))
    (chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul d).const_add c))
    h4.self_of_nhds h5.self_of_nhds
  simp only [mul_comm (PowerExt.real.pow (b⁻¹ * _) (n + -1))] at hp
  refine const_mul_d hp h ?_
  have n1 := A.ne_zero _ _ h3.self_of_nhds
  have n2 := K.ne_zero _ _ h2.self_of_nhds
  have n3 := K.ne_zero _ _ h3.self_of_nhds
  have s0 : Interp.real.sin (c + d * t) ≠ 0 := right_ne_zero_of_mul n3
  rw [K.pow_add_neg_one _ n2, K.pow_add_neg_one _ n3]
  generalize PowerExt.real.pow (b⁻¹ * Interp.real.sin (c + d * t)) n = W at n1 ⊢
  generalize PowerExt.real.pow (b * (Interp.real.sin (c + d * t))⁻¹) n = V
  field_simp

end OSR.Rubi.Section4StatedPowers
