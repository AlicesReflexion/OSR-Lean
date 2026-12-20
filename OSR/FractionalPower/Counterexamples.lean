module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section1_1_1_1
public import OSR.Handoff.Lp50Algebra
public import OSR.Handoff.Lp52Algebra
public import OSR.Handoff.TrinomialWeight

@[expose] public section

/-! # Counterexamples under `fractional_powers/1`

Rules that fail under the extension although their v1 instances are proved or open. In each one the
integrand is defined near a point where an integral in the result is not: at a noninteger exponent,
or, for 1.2.1.2 #1, at a zero base, where the extension leaves a power with a variable exponent
undefined. -/

namespace OSR.FractionalPower.Counterexamples

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] CondF DefinedF evalF PowerExt.real PowerExt.complex Interp.real
  Interp.complex Function.update TrinomialWeight.coeff TrinomialWeight.weight
  TrinomialWeight.trinomial TrinomialWeight.xn TrinomialWeight.total Lp50Algebra.r1212c1

private theorem int_two {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] :
    intValue? (2 : 𝕜) = some 2 := (intValue?_eq _ _).2 (by norm_num)

private theorem not_int {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {x : 𝕜} (q d : ℤ)
    (hx : (d : 𝕜) * x = q) (hd : ¬d ∣ q) : ¬∃ k : ℤ, x = k := by
  rintro ⟨k, rfl⟩
  exact hd ⟨k, by exact_mod_cast hx.symm⟩

private theorem real_neg : ∀ᶠ x in 𝓝 (-1 : ℝ), x < 0 := gt_mem_nhds (by norm_num)

private theorem complex_neg : ∀ᶠ x in 𝓝 (-1 : ℂ), -x ∈ Complex.slitPlane :=
  continuous_neg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem neg_one_notMem : (-1 : ℂ) ∉ Complex.slitPlane := by
  norm_num [Complex.mem_slitPlane_iff]

private theorem complex_sq : ∀ᶠ x in 𝓝 (-1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
  (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- Release 1.1.1.1 #26: at `n = 2`, `p = 1/4`, all other constants `1` and `x = -1` the integrand
is defined, but the integral contains `x^(1/2)`. -/
theorem r1111c26_counterexample_holdsF_real : ¬Rubi.Section1_1_1_1.r1111c26.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1/4 else if s = "n" then 2 else 1
  have hcs : ∀ c ∈ Rubi.Section1_1_1_1.r1111c26.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Rubi.Section1_1_1_1.r1111c26, env]
    exact fun k hk => not_int 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      Rubi.Section1_1_1_1.r1111c26.body := by
    simp [Rubi.Section1_1_1_1.r1111c26, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      hne.mono fun x hx => Or.inl (sq_pos_of_ne_zero hx)⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Rubi.Section1_1_1_1.r1111c26, env] at hI
  exact hI.elim (by norm_num) (not_int (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem r1111c26_counterexample_holdsF_complex : ¬Rubi.Section1_1_1_1.r1111c26.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1/4 else if s = "n" then 2 else 1
  have hcs : ∀ c ∈ Rubi.Section1_1_1_1.r1111c26.conditions, CondF Interp.complex PowerExt.complex
      env c := by
    simp [Rubi.Section1_1_1_1.r1111c26, env]
    exact fun k hk => not_int 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      Rubi.Section1_1_1_1.r1111c26.body := by
    simp [Rubi.Section1_1_1_1.r1111c26, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      complex_sq.mono fun x hx => Or.inl hx⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Rubi.Section1_1_1_1.r1111c26, env] at hI
  exact hI.elim neg_one_notMem (not_int (1) 2 (by norm_num) (by norm_num))

/-- Release 1.1.1.1 #37: at `i = 2`, `p = 1/4`, all other constants `1` and `x = -1` the integrand
is defined, but the integral contains a power of `x` with exponent in `1/2 + ℤ`. -/
theorem r1111c37_counterexample_holdsF_real : ¬Rubi.Section1_1_1_1.r1111c37.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1/4 else if s = "i" then 2 else 1
  have hcs : ∀ c ∈ Rubi.Section1_1_1_1.r1111c37.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Rubi.Section1_1_1_1.r1111c37, env]
    exact fun k hk => not_int 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      Rubi.Section1_1_1_1.r1111c37.body := by
    simp [Rubi.Section1_1_1_1.r1111c37, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      hne.mono fun x hx => Or.inl (sq_pos_of_ne_zero hx)⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Rubi.Section1_1_1_1.r1111c37, env] at hI
  exact hI.elim (by norm_num) (not_int (3) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem r1111c37_counterexample_holdsF_complex : ¬Rubi.Section1_1_1_1.r1111c37.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1/4 else if s = "i" then 2 else 1
  have hcs : ∀ c ∈ Rubi.Section1_1_1_1.r1111c37.conditions, CondF Interp.complex PowerExt.complex
      env c := by
    simp [Rubi.Section1_1_1_1.r1111c37, env]
    exact fun k hk => not_int 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      Rubi.Section1_1_1_1.r1111c37.body := by
    simp [Rubi.Section1_1_1_1.r1111c37, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      complex_sq.mono fun x hx => Or.inl hx⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Rubi.Section1_1_1_1.r1111c37, env] at hI
  exact hI.elim neg_one_notMem (not_int (3) 2 (by norm_num) (by norm_num))

/-- Release 1.2.1.2 #1 with its nondegeneracy condition: at `a = d = 1`, all other constants `0`,
the integrand is `1`, but the integral contains `(b / 2 + c x)^(2 p)`, a power of `0`. -/
theorem r1212c1Nondeg_counterexample_holdsF_real : ¬Lp50Algebra.r1212c1Nondeg.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "d" then 1 else if s = "a" then 1 else 0
  have hcs : ∀ c ∈ Lp50Algebra.r1212c1Nondeg.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp50Algebra.r1212c1Nondeg, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      Lp50Algebra.r1212c1Nondeg.body := by
    simp [Lp50Algebra.r1212c1Nondeg, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs (1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp50Algebra.r1212c1Nondeg, env] at hI

/-- The same constants over `ℂ`. -/
theorem r1212c1Nondeg_counterexample_holdsF_complex : ¬Lp50Algebra.r1212c1Nondeg.HoldsF .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "d" then 1 else if s = "a" then 1 else 0
  have hcs : ∀ c ∈ Lp50Algebra.r1212c1Nondeg.conditions, CondF Interp.complex PowerExt.complex env
    c := by
    simp [Lp50Algebra.r1212c1Nondeg, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      Lp50Algebra.r1212c1Nondeg.body := by
    simp [Lp50Algebra.r1212c1Nondeg, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs (1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp50Algebra.r1212c1Nondeg, env] at hI

/-- Release 1.2.1.2 #79: at `e = -1`, `m = 1/2`, `a = 1`, `b = c = 0` and `x = -1` the integrand
is defined, but the integral contains `x^(1/2)`. -/
theorem r1212c79_counterexample_holdsF_real : ¬Lp52Algebra.r1212c79.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "e" then -1 else if s = "a" then 1 else if s = "m" then
    1/2 else 0
  have hcs : ∀ c ∈ Lp52Algebra.r1212c79.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp52Algebra.r1212c79, env]
    norm_num [Real.rpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      Lp52Algebra.r1212c79.body := by
    simp [Lp52Algebra.r1212c79, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨real_neg.mono fun x hx => Or.inl hx, Eventually.of_forall fun x => Or.inl
      ⟨2, int_two, by norm_num⟩, int_two⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp52Algebra.r1212c79, env] at hI
  exact hI.1.elim (by norm_num) (not_int (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem r1212c79_counterexample_holdsF_complex : ¬Lp52Algebra.r1212c79.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "e" then -1 else if s = "a" then 1 else if s = "m" then
    1/2 else 0
  have hcs : ∀ c ∈ Lp52Algebra.r1212c79.conditions, CondF Interp.complex PowerExt.complex env c :=
    by
    simp [Lp52Algebra.r1212c79, env]
    refine ⟨Or.inl ⟨2, int_two⟩, ?_⟩
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      Lp52Algebra.r1212c79.body := by
    simp [Lp52Algebra.r1212c79, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨complex_neg.mono fun x hx => Or.inl hx, ⟨Eventually.of_forall fun x => Or.inl
      ⟨2, int_two, by norm_num⟩, int_two⟩,
      Or.inl ⟨-1, (intValue?_eq _ _).2 (by norm_num), fun _ => by simp [FnC.sqrt]⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp52Algebra.r1212c79, env] at hI
  exact hI.1.elim neg_one_notMem (not_int (1) 2 (by norm_num) (by norm_num))

/-- 1.2.3.4 #35 with the numerator split: at `f = -1`, `m = 1/2` and `x = -1` the integrand is
defined, but the first integral contains `x^(1/2)`. -/
theorem split35_counterexample_holdsF_real : ¬TrinomialWeight.split35.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then -1 else if s = "m" then 1/2 else if s = "b" then
    1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then -2 else 0
  have hcs : ∀ c ∈ TrinomialWeight.split35.conditions, CondF Interp.real PowerExt.real env c := by
    simp [TrinomialWeight.split35, env]
    exact ⟨⟨1, (intValue?_eq _ _).2 (by simp)⟩, -2, (intValue?_eq _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      TrinomialWeight.split35.body := by
    simp [TrinomialWeight.split35, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨real_neg.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, -2, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [TrinomialWeight.split35, env] at hI
  exact hI.1.elim (by norm_num) (not_int (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem split35_counterexample_holdsF_complex : ¬TrinomialWeight.split35.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then -1 else if s = "m" then 1/2 else if s = "b" then
    1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then -2 else 0
  have hcs : ∀ c ∈ TrinomialWeight.split35.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [TrinomialWeight.split35, env]
    exact ⟨⟨1, (intValue?_eq _ _).2 (by simp)⟩, -2, (intValue?_eq _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      TrinomialWeight.split35.body := by
    simp [TrinomialWeight.split35, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨complex_neg.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr
      ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, -2, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [TrinomialWeight.split35, env] at hI
  exact hI.1.elim neg_one_notMem (not_int (1) 2 (by norm_num) (by norm_num))

/-- 1.2.3.4 #39 with the numerator split: at `f = -1`, `m = -3/2` and `x = -1` the integrand is
defined, but the first integral contains `x^(-3/2)`. -/
theorem split39_counterexample_holdsF_real : ¬TrinomialWeight.split39.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then -1 else if s = "m" then -3/2 else if s = "b"
    then 1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then 1 else 0
  have hcs : ∀ c ∈ TrinomialWeight.split39.conditions, CondF Interp.real PowerExt.real env c := by
    simp [TrinomialWeight.split39, env]
    exact ⟨⟨1, (intValue?_eq _ _).2 (by simp)⟩, by norm_num, 1, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      TrinomialWeight.split39.body := by
    simp [TrinomialWeight.split39, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨real_neg.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [TrinomialWeight.split39, env] at hI
  exact hI.1.elim (by norm_num) (not_int (-3) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem split39_counterexample_holdsF_complex : ¬TrinomialWeight.split39.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then -1 else if s = "m" then -3/2 else if s = "b"
    then 1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then 1 else 0
  have hcs : ∀ c ∈ TrinomialWeight.split39.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [TrinomialWeight.split39, env]
    exact ⟨⟨1, (intValue?_eq _ _).2 (by simp)⟩, by norm_num, 1, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      TrinomialWeight.split39.body := by
    simp [TrinomialWeight.split39, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨complex_neg.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr
      ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [TrinomialWeight.split39, env] at hI
  exact hI.1.elim neg_one_notMem (not_int (-3) 2 (by norm_num) (by norm_num))

end OSR.FractionalPower.Counterexamples
