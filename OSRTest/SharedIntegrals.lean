module

public import OSR.HeadSemantics
public import OSR.Toolkit.ReductionFormula
public import OSR.Rubi.C4.S4_7_6.Stated2
public import OSR.Rubi.C5.S5_1_3.Stated2
public import OSR.Rubi.C5.S5_1_4.Stated2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

public section

/-! Integration by parts where the second integrand contains the first integral
(`OSR/Toolkit/SharedIntegrals.lean`): for one rule of each lemma, over ℝ and over ℂ, parameters,
a point, and antiderivatives near it that satisfy every hypothesis of the statement. So the
statements are not vacuous. -/

namespace OSRTest.SharedIntegrals

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The hypotheses of `AntiderivSharedHoldsF` can be satisfied: some parameters satisfy the
conditions, the integrand is defined around some point, and near it each integral of the result has
an antiderivative; the second integrand contains the first antiderivative. -/
def HasInstance (I : Interp 𝕜) (P : PowerExt I) (r : CRule) : Prop :=
  ∃ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (t : 𝕜),
    (∀ c ∈ r.conditions, CondF I P env c) ∧
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) r.body) ∧
        ∀ᶠ v in 𝓝 t, ∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
          (evalF I P (recEnv env (r.integrals.map (·.1)) Φ "x" v) i.2) v

/-- `HasInstance`, read with the simpler `val` and `Dom`. -/
def HasReading (I : Interp 𝕜) (P : PowerExt I) (r : CRule) : Prop :=
  ∃ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (t : 𝕜),
    Conds I P env r.conditions ∧
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) r.body) ∧
        ∀ᶠ v in 𝓝 t, ∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
          (val I P (recEnv env (r.integrals.map (·.1)) Φ "x" v) i.2) v

theorem HasReading.hasInstance [CharZero 𝕜] (L : Laws I P) {r : CRule} (h : HasReading I P r) :
    HasInstance I P r := by
  obtain ⟨env, Φ, t, a, b, c⟩ := h
  refine ⟨env, Φ, t, ?_, b.mono fun v h => (L.read _ _).2.2 h, c.mono fun v h i hi => ?_⟩
  · revert a
    generalize r.conditions = cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro h d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact (L.cond env _).2 h.1
      · exact ih h.2 d hd
  · rw [(L.read _ _).1]
    exact h i hi

/-- `shared_by_parts`: `∫ x sec² x tan x`, with `u = ∫ sec² x tan x = tan² x / 2` and
`∫ u = (tan x - x) / 2`. -/
theorem linear_factor [CharZero 𝕜] (L : Laws I P) (h : I.lt 0 1) {t : 𝕜} (ht : t ≠ 0)
    (hs : I.sin t ≠ 0) (hc : I.cos t ≠ 0) : HasInstance I P OSR.Rubi.S4_7_6.listRule26 := by
  have F := L.fn
  have near : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ I.sin v ≠ 0 ∧ I.cos v ≠ 0 :=
    (eventually_ne_nhds ht).and (((F.sin t).continuousAt.eventually_ne hs).and
      ((F.cos t).continuousAt.eventually_ne hc))
  have p1 : ∀ u, P.pow u 1 = u := L.pow.pow_one
  have p2 : ∀ u, P.pow u 2 = u ^ 2 := L.pow.pow_two
  have d1 : ∀ u, u ≠ 0 → P.powDefined u 1 := fun u h => by simpa using L.pow.int_defined u 1 h
  have d2 : ∀ u, u ≠ 0 → P.powDefined u 2 := fun u h => by simpa using L.pow.int_defined u 2 h
  have p0 : ∀ u, P.pow u 0 = 1 := fun u => by simpa using L.pow.pow_int u 0
  refine HasReading.hasInstance L
    ⟨fun n => if n = "a" ∨ n = "c" then 0 else if n = "n" then 2 else 1,
    fun n v => if n = "I1" then 2⁻¹ * I.tan v ^ 2 else 2⁻¹ * (I.tan v - v), t, ?_, ?_, ?_⟩
  · simp only [OSR.Rubi.S4_7_6.listRule26, Conds, CondVal, Dom, val, String.reduceEq, or_self,
      ite_true, ite_false, true_and, and_true, Int.cast_one, Int.cast_zero, h, ne_eq,
      one_ne_zero, not_false_eq_true, OfNat.ofNat_ne_zero, Int.cast_neg, Int.cast_ofNat]
    exact ⟨⟨1, by simp⟩, .inl ⟨by simp, 1, by simp⟩⟩
  · filter_upwards [near] with v ⟨h0, h1, h2⟩
    have s0 : I.fn .sec v ≠ 0 := by rw [F.sec_eq]; exact inv_ne_zero h2
    have t0 : I.tan v ≠ 0 := by rw [F.tan_eq]; exact mul_ne_zero h1 (inv_ne_zero h2)
    simpa [OSR.Rubi.S4_7_6.listRule26, Dom, val, F.sec_of v h2, F.tan_of v h2, h2] using
      ⟨⟨d1 v h0, d2 _ s0⟩, d1 _ t0⟩
  · filter_upwards [near] with v ⟨h0, h1, h2⟩
    have dt := (FnDeriv.tan F (F.tan_of v h2) rfl).1
    have sq : I.fn .sec v ^ 2 = 1 + I.tan v ^ 2 := by
      rw [F.sec_eq, F.tan_eq]
      field_simp
      linear_combination -F.sq v
    simp [OSR.Rubi.S4_7_6.listRule26, val, recEnv, p1, p2, p0]
    refine ⟨((dt.pow 2).const_mul 2⁻¹).congr_deriv ?_,
      ((dt.sub (hasDerivAt_id v)).const_mul 2⁻¹).congr_deriv ?_⟩
    · rw [sq]
      push_cast
      ring
    · ring

/-- `shared_reduction`: `∫ (1 - x ^ 2) arcsin x`, with `u = ∫ (1 - x ^ 2) = x - x ^ 3 / 3` and
`∫ u / √(1 - x ^ 2) = √(1 - x ^ 2) (x ^ 2 - 7) / 9`. -/
theorem constant_coefficient [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (h : I.lt 0 1)
    (hr : I.rootDefined 1 2) (ha : I.fnDefined .arcsin 0) :
    HasInstance I P OSR.Rubi.S5_1_3.rule7 := by
  have c : ∀ v : 𝕜, HasDerivAt (fun v : 𝕜 => 1 + -v ^ 2) (-(2 * v)) v := fun v => by
    simpa using ((hasDerivAt_pow 2 v).neg).const_add 1
  have near : ∀ᶠ v in 𝓝 (0 : 𝕜), I.fnDefined .arcsin v ∧ I.rootDefined (1 + -v ^ 2) 2 ∧
      1 + -v ^ 2 ≠ 0 := by
    refine (ic.arcsin_nhds 0 ha (by simp)).and (.and ?_ ?_)
    · exact (c 0).continuousAt.tendsto.eventually (by simpa using ic.root_nhds 1 hr one_ne_zero)
    · exact (c 0).continuousAt.eventually_ne (by simp)
  have p1 : ∀ u, P.pow u 1 = u := L.pow.pow_one
  have d1 : ∀ u, u ≠ 0 → P.powDefined u 1 := fun u h => by simpa using L.pow.int_defined u 1 h
  refine HasReading.hasInstance L
    ⟨fun n => if n = "a" then 0 else if n = "e" then -1 else 1,
    fun n v => if n = "I1" then v - 3⁻¹ * v ^ 3 else
      9⁻¹ * (I.root (1 + -v ^ 2) 2 * (v ^ 2 - 7)), 0, ?_, ?_, ?_⟩
  · simp [OSR.Rubi.S5_1_3.rule7, Conds, CondVal, Dom, val, h]
    exact ⟨1, by simp⟩
  · filter_upwards [near] with v ⟨h0, h1, h2⟩
    simpa [OSR.Rubi.S5_1_3.rule7, Dom, val, h0] using d1 _ h2
  · filter_upwards [near] with v ⟨h0, h1, h2⟩
    have q := ic.root_ne h1 h2
    have e := ic.root_sq _ h1
    have dr := (ic.root _ h1 h2).comp v (c v)
    simp [OSR.Rubi.S5_1_3.rule7, val, recEnv, p1]
    refine ⟨((hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).const_mul 3⁻¹)).congr_deriv ?_,
      ((dr.mul ((hasDerivAt_pow 2 v).sub_const 7)).const_mul 9⁻¹).congr_deriv ?_⟩
    · push_cast
      ring
    · simp only [Function.comp_def]
      push_cast
      field_simp
      linear_combination 6 * v * e

/-- `shared_factor`: `∫ x √(1 - x ^ 2) arcsin x`,
with `u = ∫ x √(1 - x ^ 2) = -(1 - x ^ 2) ^ (3/2) / 3`
and `∫ u / √(1 - x ^ 2) = (x ^ 3 / 3 - x) / 3`. -/
theorem constant_quotient [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (h : I.lt 0 1) {t : 𝕜}
    (ht : t ≠ 0) (hr : I.rootDefined (1 + -t ^ 2) 2) (h1 : 1 + -t ^ 2 ≠ 0)
    (ha : I.fnDefined .arcsin t) : HasInstance I P OSR.Rubi.S5_1_4.rule15 := by
  have c : ∀ v : 𝕜, HasDerivAt (fun v : 𝕜 => 1 + -v ^ 2) (-(2 * v)) v := fun v => by
    simpa using ((hasDerivAt_pow 2 v).neg).const_add 1
  have near : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ I.fnDefined .arcsin v ∧ I.rootDefined (1 + -v ^ 2) 2 ∧
      1 + -v ^ 2 ≠ 0 :=
    (eventually_ne_nhds ht).and ((ic.arcsin_nhds t ha (by rwa [sub_eq_add_neg])).and
      (((c t).continuousAt.tendsto.eventually (ic.root_nhds _ hr h1)).and
        ((c t).continuousAt.eventually_ne h1)))
  have p1 : ∀ u, P.pow u 1 = u := L.pow.pow_one
  have d1 : ∀ u, u ≠ 0 → P.powDefined u 1 := fun u h => by simpa using L.pow.int_defined u 1 h
  refine HasReading.hasInstance L
    ⟨fun n => if n = "a" then 0 else if n = "e" then -1 else
      if n = "p" then 2⁻¹ else 1,
    fun n v => if n = "I1" then -(3⁻¹ * I.root (1 + -v ^ 2) 2 ^ 3) else
      3⁻¹ * (3⁻¹ * v ^ 3 - v), t, ?_, ?_, ?_⟩
  · simp [OSR.Rubi.S5_1_4.rule15, Conds, CondVal, Dom, val, h]
    exact ⟨⟨0, by simp⟩, by
      intro h
      have : (1 : 𝕜) = 0 := by linear_combination h
      exact one_ne_zero this, .inl ⟨1, by norm_num⟩,
      .inl ⟨1, by norm_num⟩, .inl (by norm_num; exact h),
      .inl (by norm_num; exact h)⟩
  · filter_upwards [near] with v ⟨h0, h1, h2, h3⟩
    simpa [OSR.Rubi.S5_1_4.rule15, Dom, val, h1] using ⟨d1 v h0, L.root_pow _ 2⁻¹ h2 h3⟩
  · filter_upwards [near] with v ⟨h0, h1, h2, h3⟩
    have q := ic.root_ne h2 h3
    have e := ic.root_sq _ h2
    have dr := (ic.root _ h2 h3).comp v (c v)
    simp [OSR.Rubi.S5_1_4.rule15, val, recEnv, p1, L.pow_half _ h3]
    refine ⟨(((dr.pow 3).const_mul 3⁻¹).neg).congr_deriv ?_,
      ((((hasDerivAt_pow 3 v).const_mul 3⁻¹).sub (hasDerivAt_id v)).const_mul 3⁻¹).congr_deriv ?_⟩
    · simp only [Function.comp_def]
      push_cast
      field_simp
    · push_cast
      field_simp
      linear_combination e

theorem linear_factor_real : HasInstance Interp.real PowerExt.real OSR.Rubi.S4_7_6.listRule26 :=
  linear_factor .real (zero_lt_one' ℝ) one_ne_zero
    (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne'
    Real.cos_one_pos.ne'

theorem linear_factor_complex :
    HasInstance Interp.complex PowerExt.complex OSR.Rubi.S4_7_6.listRule26 :=
  linear_factor .complex (by simp [Interp.complex]) one_ne_zero
    (by
      change Complex.sin 1 ≠ 0
      rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
      exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne')
    (by
      change Complex.cos 1 ≠ 0
      rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_ne_zero]
      exact Real.cos_one_pos.ne')

theorem constant_coefficient_real :
    HasInstance Interp.real PowerExt.real OSR.Rubi.S5_1_3.rule7 :=
  constant_coefficient .real .real (zero_lt_one' ℝ) (Laws.real.root_of_pos 1 (zero_lt_one' ℝ)).1
    (by simp [Interp.real])

theorem constant_coefficient_complex :
    HasInstance Interp.complex PowerExt.complex OSR.Rubi.S5_1_3.rule7 :=
  constant_coefficient .complex .complex (by simp [Interp.complex])
    (Laws.complex.root_of_pos 1 (by simp [Interp.complex])).1 (by simp [Interp.complex])

theorem constant_quotient_real :
    HasInstance Interp.real PowerExt.real OSR.Rubi.S5_1_4.rule15 :=
  constant_quotient .real .real (zero_lt_one' ℝ) (t := 2⁻¹) (by norm_num)
    (Laws.real.root_of_pos _ (show (0 : ℝ) < _ by norm_num)).1 (by norm_num)
    (by simp [Interp.real]; norm_num)

theorem constant_quotient_complex :
    HasInstance Interp.complex PowerExt.complex OSR.Rubi.S5_1_4.rule15 :=
  constant_quotient .complex .complex (by simp [Interp.complex]) (t := 2⁻¹) (by norm_num)
    (Laws.complex.root_of_pos _ (by simp [Interp.complex]; norm_num)).1 (by norm_num)
    (by
      have e : (1 : ℂ) - (2 ^ 2)⁻¹ = ((3 / 4 : ℝ) : ℂ) := by push_cast; norm_num
      simp [Interp.complex]
      rw [e]
      exact Complex.ofReal_mem_slitPlane.2 (by norm_num))

end OSRTest.SharedIntegrals
