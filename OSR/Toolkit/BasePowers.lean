module

public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.PowerSplit
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale

@[expose] public section

/-!
# Powers of a base that changes sign

* `Unscale`: the powers of `u` are defined where those of `b u` are, if `b` is positive or the
  exponent is an integer;
* `PowExp`: a power is an exponential of a logarithm, on the cut as well;
* `OffCutPowers`: where a power is defined for some exponents only, its base is a negative number
  and the exponent an integer;
* `OppositeProd`: `(1 - z) ^ p (1 + z) ^ p = (1 - z ^ 2) ^ p`, for the powers of `a + b x` and
  `c + d x` with `b c + a d = 0` and positive `a` and `c`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

variable (I P) in
/-- The powers of `u` are defined where those of `b u` are, for a positive `b` or an integer
exponent. -/
def Unscale : Prop := ∀ b u p : 𝕜, ((∃ k : ℤ, p = k) ∨ I.lt 0 b) → P.powDefined (b * u) p →
  P.powDefined u p

theorem Unscale.real : Unscale Interp.real PowerExt.real := by
  intro b u p hb h
  rcases hb with ⟨k, rfl⟩ | hb
  · exact PowerCalc.real.int_defined _ _
      (right_ne_zero_of_mul (PowerCalc.real.ne_zero _ _ h))
  · have := pos_mul_real b⁻¹ (b * u) p (inv_pos_real b hb) h
    rwa [inv_mul_cancel_left₀ (ne_of_gt hb)] at this

theorem Unscale.complex : Unscale Interp.complex PowerExt.complex := by
  intro b u p hb h
  have h0 := mul_ne_zero_iff.1 (PowerCalc.complex.ne_zero _ _ h)
  rcases hb with ⟨k, rfl⟩ | hb
  · exact PowerCalc.complex.int_defined _ _ h0.2
  · have := pos_mul_complex b⁻¹ (b * u) p (inv_pos_complex b hb) h
    rwa [inv_mul_cancel_left₀ h0.1] at this

/-- `(b u) ^ p = b ^ p u ^ p` for a positive `b` or an integer `p`. -/
theorem Unscale.split (U : Unscale I P) (A : PowerAlg I P) {b u p : 𝕜}
    (hb : (∃ k : ℤ, p = k) ∨ I.lt 0 b) (h : P.powDefined (b * u) p) :
    P.powDefined u p ∧ P.pow (b * u) p = P.pow b p * P.pow u p :=
  let hu := U b u p hb h
  ⟨hu, (A.mul_base b u p hb h hu).2⟩

variable (I P) in
/-- Powers are exponentials of logarithms, on the cut as well. -/
def PowExp : Prop := ∀ u q : 𝕜, I.lnDefined u → P.pow u q = I.exp (q * I.ln u)

theorem PowExp.real : PowExp Interp.real PowerExt.real := LogPower.real.exp_ln

theorem PowExp.complex : PowExp Interp.complex PowerExt.complex := fun u q h => by
  change u ^ q = Complex.exp (q * Complex.log u)
  rw [Complex.cpow_def_of_ne_zero h, mul_comm]

variable (I P) in
/-- Where one power of `u` is defined, all are, or `u` is negative and the exponent is an integer. -/
structure OffCutPowers : Prop where
  all_or : ∀ u p : 𝕜, P.powDefined u p →
    (∀ r, P.powDefined u r) ∨ (∃ k : ℤ, p = k) ∧ I.lt u 0
  /-- For a negative `u`, `d u ^ k` is negative if `d (-1) ^ k` is. -/
  int_of_lt : ∀ (d u m : 𝕜) (k : ℤ), I.lt u 0 → I.lt (d * (-1) ^ k) 0 →
    P.powDefined (d * u ^ k) m → ∃ j : ℤ, m = j

theorem OffCutPowers.real : OffCutPowers Interp.real PowerExt.real where
  all_or u p h := by
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · exact .inr ⟨(h.resolve_left hu.not_gt).2, hu⟩
    · exact absurd rfl (PowerCalc.real.ne_zero _ _ h)
    · exact .inl fun r => .inl hu
  int_of_lt d u m k hu hd h := by
    refine (h.resolve_left fun h0 => ?_).2
    have hu : u < 0 := hu
    have hd : d * (-1) ^ k < 0 := hd
    have e : d * u ^ k = d * (-1) ^ k * (-u) ^ k := by
      rw [mul_assoc, ← mul_zpow]; simp
    rw [e] at h0
    exact absurd h0 (mul_neg_of_neg_of_pos hd (zpow_pos (neg_pos.2 hu) k)).not_gt

theorem OffCutPowers.complex : OffCutPowers Interp.complex PowerExt.complex where
  all_or u p h := by
    by_cases hu : u ∈ Complex.slitPlane
    · exact .inl fun r => .inl hu
    · have h1 := h.resolve_left hu
      refine .inr ⟨h1.2, ?_⟩
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hu
      refine ⟨hu.2, rfl, lt_of_le_of_ne hu.1 fun h0 => h1.1 (Complex.ext h0 hu.2)⟩
  int_of_lt d u m k hu hd h := by
    refine (h.resolve_left fun h0 => ?_).2
    obtain ⟨u, rfl⟩ : ∃ r : ℝ, u = r := ⟨u.re, Complex.ext rfl (by simpa using hu.1)⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, d * (-1) ^ k = r :=
      ⟨(d * (-1) ^ k).re, Complex.ext rfl (by simpa using hd.1)⟩
    have hu : u < 0 := by simpa using hu.2.2
    have hd : r < 0 := by simpa [hr] using hd.2.2
    have e : d * (u : ℂ) ^ k = ((r * (-u) ^ k : ℝ) : ℂ) := by
      push_cast
      rw [← hr, mul_assoc, ← mul_zpow]; simp
    rw [e, Complex.ofReal_mem_slitPlane] at h0
    exact absurd h0 (mul_neg_of_neg_of_pos hd (zpow_pos (neg_pos.2 hu) k)).not_gt

/-- Where the powers `x ^ q` and `(d x ^ q) ^ m` are defined, so is `x ^ (m q)`, if `m q` is an
integer, `q` is not one, or `d (-1) ^ q` is negative. -/
theorem OffCutPowers.product (C : OffCutPowers I P) (L : Laws I P) {d q m t : 𝕜}
    (h1 : P.powDefined t q) (h2 : P.powDefined (d * P.pow t q) m)
    (h : (∃ k : ℤ, m * q = k) ∨ (¬ ∃ k : ℤ, q = k) ∨ I.lt (d * P.pow (-1) q) 0) :
    P.powDefined t (m * q) := by
  have h0 := L.pow.ne_zero _ _ h1
  rcases C.all_or t q h1 with h3 | ⟨⟨k, rfl⟩, h3⟩
  · exact h3 _
  · rcases h with ⟨j, h⟩ | h | h
    · rw [h]; exact L.pow.int_defined _ j h0
    · exact absurd ⟨k, rfl⟩ h
    · rw [L.pow.pow_int] at h h2
      obtain ⟨j, rfl⟩ := C.int_of_lt d t m k h3 h h2
      rw [← Int.cast_mul]
      exact L.pow.int_defined _ _ h0

variable (I P) in
/-- `(1 - z) ^ p (1 + z) ^ p = ((1 - z) (1 + z)) ^ p` where both powers on the left are defined. -/
def OppositeProd : Prop := ∀ z p : 𝕜, P.powDefined (1 - z) p → P.powDefined (1 + z) p →
  P.powDefined ((1 - z) * (1 + z)) p ∧
    P.pow ((1 - z) * (1 + z)) p = P.pow (1 - z) p * P.pow (1 + z) p

theorem OppositeProd.real : OppositeProd Interp.real PowerExt.real := by
  intro z p h1 h2
  have h : PowerExt.real.powDefined ((1 - z) * (1 + z)) p := by
    rcases h1 with h1 | ⟨h1, h⟩
    · rcases h2 with h2 | ⟨h2, h⟩
      · exact .inl (mul_pos h1 h2)
      · exact .inr ⟨mul_ne_zero (ne_of_gt h1) h2, h⟩
    · exact .inr ⟨mul_ne_zero h1 (PowerCalc.real.ne_zero _ _ h2), h⟩
  exact ⟨h, (split_one_sub_sq_real z p h).2.2⟩

theorem OppositeProd.complex : OppositeProd Interp.complex PowerExt.complex := by
  intro z p h1 h2
  have h : PowerExt.complex.powDefined ((1 - z) * (1 + z)) p := by
    have h1' := PowerCalc.complex.ne_zero _ _ h1
    have h2' := PowerCalc.complex.ne_zero _ _ h2
    rcases h1 with h1 | ⟨-, h⟩
    · rcases h2 with h2 | ⟨-, h⟩
      · refine .inl ?_
        have hre : ((1 - z) * (1 + z)).re = 1 - z.re ^ 2 + z.im ^ 2 := by simp; ring
        have him : ((1 - z) * (1 + z)).im = -(2 * z.re * z.im) := by simp; ring
        rw [Complex.mem_slitPlane_iff] at h1 h2 ⊢
        rw [hre, him]
        by_cases hi : z.im = 0
        · left
          have h1' : 0 < 1 - z.re := by simpa [hi] using h1
          have h2' : 0 < 1 + z.re := by simpa [hi] using h2
          rw [hi]
          nlinarith [mul_pos h1' h2']
        · by_cases hr : z.re = 0
          · left; rw [hr]; positivity
          · right; simp [hi, hr]
      · exact .inr ⟨mul_ne_zero h1' h2', h⟩
    · exact .inr ⟨mul_ne_zero h1' h2', h⟩
  exact ⟨h, (split_one_sub_sq_complex z p h).2.2⟩

/-- `(a + b x) ^ p (c + d x) ^ p = (a c + b d x ^ 2) ^ p` for `b c + a d = 0` and positive `a` and
`c`. -/
theorem OppositeProd.linear (Q : OppositeProd I P) (L : Laws I P) (S : ScaleLaws I P)
    (U : Unscale I P) {a b c d p x : 𝕜} (hq : b * c + a * d = 0) (ha : I.lt 0 a) (hc : I.lt 0 c)
    (h1 : P.powDefined (a + b * x) p) (h2 : P.powDefined (c + d * x) p) :
    PowerIs P (a * c + b * d * x ^ 2) p (P.pow (a + b * x) p * P.pow (c + d * x) p) := by
  have ha0 := (L.root_of_pos a ha).2
  have hc0 := (L.root_of_pos c hc).2
  have hd : d = -(b * c) / a := by field_simp; linear_combination hq
  have e1 : a + b * x = a * (1 - -(b * x / a)) := by field_simp; ring
  have e2 : c + d * x = c * (1 + -(b * x / a)) := by rw [hd]; field_simp
  have e3 : a * c + b * d * x ^ 2 = a * (c * ((1 - -(b * x / a)) * (1 + -(b * x / a)))) := by
    rw [hd]; field_simp; ring
  rw [e1] at h1 ⊢
  rw [e2] at h2 ⊢
  rw [e3]
  generalize -(b * x / a) = z at *
  have scaled : ∀ {e u : 𝕜}, I.lt 0 e → P.powDefined (e * u) p → P.powDefined u p →
      P.pow (e * u) p = P.pow e p * P.pow u p := fun he h h' => (L.alg.mul_base _ _ _ (.inr he) h h').2
  have h3 := U a _ p (.inr ha) h1
  have h4 := U c _ p (.inr hc) h2
  obtain ⟨h5, h6⟩ := Q z p h3 h4
  have h7 := S.scale c _ p (.inr hc) hc0 h5
  have h8 := S.scale a _ p (.inr ha) ha0 h7
  refine ⟨h8, ?_⟩
  rw [scaled ha h8 h7, scaled hc h7 h5, h6, scaled ha h1 h3, scaled hc h2 h4]
  ring

end OSR.Toolkit
