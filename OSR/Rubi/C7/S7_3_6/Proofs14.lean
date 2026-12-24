module

public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Toolkit.ReciprocalPowers
public import OSR.Toolkit.ScaledConjugatePowers
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: exponentials of `arctanh(1/(a x))` with the substitution `y = 1/x`

With `w = 1/(a x)` the exponential is `(1 + w)^(n/2)/(1 - w)^(n/2)` wherever `arctanh(w)` has a value (`conjugatePowers_arctanh`). -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule48_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals rule48.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  simp only [rule48, Toolkit.Statements.src, Toolkit.Statements.num, Toolkit.Statements.inv, Toolkit.Statements.lp39HyperRules_den, Toolkit.Statements.y, Toolkit.Statements.one, Toolkit.Statements.mone, Toolkit.Statements.two, Toolkit.Statements.oddHalf, Toolkit.Statements.plusHalf, Toolkit.Statements.n, Toolkit.Statements.a, Toolkit.Statements.x] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1]
    simp only [inv_pow]
    field_simp

theorem rule48_v2fractional_real : rule48.HoldsF .real := rule48_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule48_v2fractional_complex : rule48.HoldsF .complex :=
  rule48_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule49_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule49.conditions rule49.body rule49.result rule49.integrals rule49.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  simp only [rule49, Toolkit.Statements.src, Toolkit.Statements.num, Toolkit.Statements.inv, Toolkit.Statements.lp39HyperRules_den, Toolkit.Statements.y, Toolkit.Statements.one, Toolkit.Statements.mone, Toolkit.Statements.two, Toolkit.Statements.oddHalf, Toolkit.Statements.plusHalf, Toolkit.Statements.n, Toolkit.Statements.a, Toolkit.Statements.x] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1, r2]
    field_simp

theorem rule49_v2fractional_real : rule49.HoldsF .real := rule49_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule49_v2fractional_complex : rule49.HoldsF .complex :=
  rule49_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule50_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals rule50.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  simp only [rule50] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · simp only [inv_pow]
    field_simp

theorem rule50_v2fractional_real : rule50.HoldsF .real := rule50_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule50_v2fractional_complex : rule50.HoldsF .complex :=
  rule50_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule51_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals rule51.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  simp only [rule51] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2]
    field_simp

theorem rule51_v2fractional_real : rule51.HoldsF .real := rule51_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule51_v2fractional_complex : rule51.HoldsF .complex :=
  rule51_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule54_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals rule54.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "d") (env "n"), fun t ht => ?_⟩
  simp only [rule54] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, w0, hs⟩ := ht
  obtain ⟨hd, hp, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + -(env "a" * t)⁻¹)) := by
    field_simp
    linear_combination hd
  have eV : env "d" + env "c" * t⁻¹ = env "d" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU, eV]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ u1)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn u1 (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  have q2 : P.powDefined t⁻¹ 2 := by simpa using L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have p2 : P.pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  obtain ⟨y1, y2⟩ := u3 2 q2
  rw [add_comm] at y1 y2
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, p2, mul_assoc T, ← s3]
    field_simp
  · simp [t0, *]
  · ring

theorem rule54_v2fractional_real : rule54.HoldsF .real := rule54_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule54_v2fractional_complex : rule54.HoldsF .complex :=
  rule54_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule55_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals rule55.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "d") (env "p"), fun t ht => ?_⟩
  simp only [rule55] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, w0, hs⟩ := ht
  obtain ⟨hp, hd⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + env "c" * t⁻¹ * (env "d")⁻¹)) := by field_simp; ring
  rw [eU] at hU
  simp only [eU]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (.inl hp) hd rfl u1
  have q2 : P.powDefined t⁻¹ 2 := by simpa using L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have p2 : P.pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  obtain ⟨y1, y2⟩ := u3 2 q2
  rw [add_comm] at y1 y2
  have eN : P.pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = (P.pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, p2, d3, eN]
    field_simp
  · simp [t0, *]
  · ring

theorem rule55_v2fractional_real : rule55.HoldsF .real := rule55_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule55_v2fractional_complex : rule55.HoldsF .complex :=
  rule55_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule58_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals rule58.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "d") (env "n"), fun t ht => ?_⟩
  simp only [rule58] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + -(env "a" * t)⁻¹)) := by
    field_simp
    linear_combination hd
  have eV : env "d" + env "c" * t⁻¹ = env "d" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU, eV]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ u1)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn u1 (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  obtain ⟨y1, y2⟩ := u3 _ r1
  rw [show env "m" + 2 + env "p" = env "m" + env "p" + 2 by ring] at y1 y2
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, r2, mul_assoc, mul_assoc T, ← s3]
    field_simp
  · simp [t0, *]
  · ring

theorem rule58_v2fractional_real : rule58.HoldsF .real := rule58_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule58_v2fractional_complex : rule58.HoldsF .complex :=
  rule58_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule61_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule61.conditions rule61.body rule61.result rule61.integrals rule61.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "n"), fun t ht => ?_⟩
  simp only [rule61, Toolkit.Statements.src, Toolkit.Statements.num, Toolkit.Statements.inv, Toolkit.Statements.lp39HyperRules_den, Toolkit.Statements.y, Toolkit.Statements.one, Toolkit.Statements.mone, Toolkit.Statements.two, Toolkit.Statements.oddHalf, Toolkit.Statements.plusHalf, Toolkit.Statements.n, Toolkit.Statements.a, Toolkit.Statements.x] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU]
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn hU (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [← s3]
    simp only [inv_pow]
    field_simp
  · simp [t0, *]
  · ring

theorem rule61_v2fractional_real : rule61.HoldsF .real := rule61_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule61_v2fractional_complex : rule61.HoldsF .complex :=
  rule61_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule63_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals rule63.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "n"), fun t ht => ?_⟩
  simp only [rule63] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU]
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn hU (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2, mul_assoc, ← s3]
    field_simp
  · simp [t0, *]
  · ring

theorem rule63_v2fractional_real : rule63.HoldsF .real := rule63_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule63_v2fractional_complex : rule63.HoldsF .complex :=
  rule63_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule62_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals rule62.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rule62] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3]
    simp only [inv_pow]
    field_simp
  · simp [t0, *]
  · ring

theorem rule62_v2fractional_real : rule62.HoldsF .real := rule62_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule62_v2fractional_complex : rule62.HoldsF .complex :=
  rule62_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule64_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals rule64.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rule64] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2]
    field_simp
  · simp [t0, *]
  · ring

theorem rule64_v2fractional_real : rule64.HoldsF .real := rule64_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule64_v2fractional_complex : rule64.HoldsF .complex :=
  rule64_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule65_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule65.conditions rule65.body rule65.result rule65.integrals rule65.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rule65] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2]
    field_simp
  · simp [t0, *]
  · linear_combination -P.pow (env "c") (env "p") * z * r4

theorem rule65_v2fractional_real : rule65.HoldsF .real := rule65_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule65_v2fractional_complex : rule65.HoldsF .complex :=
  rule65_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule78_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule78.conditions rule78.body rule78.result rule78.integrals rule78.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rule78] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul (eU ▸ L.pow.ne_zero _ _ hU)
  obtain ⟨d1, d2, d3⟩ := L.split_constant J hp hc0 eU hU
  have e1 := C.both L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, mul_assoc, e1]
    simp only [inv_pow]
    field_simp
  · simp [t0, *]
  · ring

theorem rule78_v2fractional_real : rule78.HoldsF .real := rule78_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule78_v2fractional_complex : rule78.HoldsF .complex :=
  rule78_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule79_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals rule79.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rule79] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul (eU ▸ L.pow.ne_zero _ _ hU)
  obtain ⟨d1, d2, d3⟩ := L.split_constant J hp hc0 eU hU
  have e1 := C.both L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2, mul_assoc (P.pow t (env "m")), mul_assoc (P.pow (env "c") (env "p")), e1]
    field_simp
  · simp [t0, *]
  · ring

theorem rule79_v2fractional_real : rule79.HoldsF .real := rule79_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule79_v2fractional_complex : rule79.HoldsF .complex :=
  rule79_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

theorem rule80_holdsF (F : FunLaws I P) (J : PowerIdentities I P) :
    AntiderivSubstHoldsF I P "x" rule80.conditions rule80.body rule80.result rule80.integrals rule80.substs := by
  have L := F.toLaws
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rule80] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul (eU ▸ L.pow.ne_zero _ _ hU)
  obtain ⟨d1, d2, d3⟩ := L.split_constant J hp hc0 eU hU
  have e1 := C.both L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2, mul_assoc (P.pow t (env "m")), mul_assoc (P.pow (env "c") (env "p")), e1]
    field_simp
  · simp [t0, *]
  · linear_combination -P.pow (env "c") (env "p") * z * r4

theorem rule80_v2fractional_real : rule80.HoldsF .real := rule80_holdsF FunLaws.real (PowerIdentities.realWith Interp.real.ext)

theorem rule80_v2fractional_complex : rule80.HoldsF .complex :=
  rule80_holdsF FunLaws.complex (PowerIdentities.complexWith Interp.complex.ext)

end OSR.Rubi.S7_3_6
