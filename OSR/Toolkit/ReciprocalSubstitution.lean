module

public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.PolyLog

@[expose] public section

/-!
# The substitution `y = 1/x`

`antiderivSubstHoldsF_reciprocal` proves `∫ F dx = -(∫ H dy)[y = 1/x]` from `F = H(1/x) · x⁻²`,
which the lemmas of `OSR.Toolkit.CarriedIntegrand` and the ones here build up along the integrand.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

section

variable {𝕜 : Type} [Field 𝕜] {I : Interp 𝕜}

/-- `(1/u) ^ (-p) = u ^ p`. -/
def PowerReciprocal (P : PowerExt I) : Prop :=
  ∀ u p, P.powDefined u p → P.powDefined u⁻¹ (-p) ∧ P.pow u⁻¹ (-p) = P.pow u p

end

theorem PowerReciprocal.real : PowerReciprocal PowerExt.real := by
  rintro u p (hu | ⟨hu, k, rfl⟩)
  · refine ⟨.inl (inv_pos.2 hu), ?_⟩
    change u⁻¹ ^ (-p) = u ^ p
    rw [Real.rpow_neg (inv_pos.2 hu).le, Real.inv_rpow hu.le, inv_inv]
  · refine ⟨.inr ⟨inv_ne_zero hu, -k, by push_cast; ring⟩, ?_⟩
    change u⁻¹ ^ (-(k : ℝ)) = u ^ (k : ℝ)
    rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg, inv_zpow, inv_inv]

theorem reciprocal_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) : z⁻¹ ∈ Complex.slitPlane := by
  have h0 := Complex.normSq_pos.2 (Complex.slitPlane_ne_zero hz)
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rw [Complex.inv_re, Complex.inv_im]
  exact hz.imp (fun h => div_pos h h0) fun h => div_ne_zero (neg_ne_zero.2 h) h0.ne'

theorem PowerReciprocal.complex : PowerReciprocal PowerExt.complex := by
  rintro u p (hu | ⟨hu, k, rfl⟩)
  · refine ⟨.inl (reciprocal_mem_slitPlane hu), ?_⟩
    change u⁻¹ ^ (-p) = u ^ p
    rw [Complex.cpow_neg, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hu), inv_inv]
  · refine ⟨.inr ⟨inv_ne_zero hu, -k, by push_cast; ring⟩, ?_⟩
    change u⁻¹ ^ (-(k : ℂ)) = u ^ (k : ℂ)
    rw [← Int.cast_neg, Complex.cpow_intCast, Complex.cpow_intCast, zpow_neg, inv_zpow, inv_inv]

theorem PowerReciprocal.realWith (E : Ext ℝ) : PowerReciprocal (PowerExt.realWith E) := PowerReciprocal.real

theorem PowerReciprocal.complexWith (E : Ext ℂ) : PowerReciprocal (PowerExt.complexWith E) := PowerReciprocal.complex

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {A B env : String → 𝕜} {v w : 𝕜} {x n m j : String} {a b c d a' b' h e f : Expr}

theorem Carry.assoc (h₁ : Carry I P w A B (.app2 .mul a (.app2 .mul b c)) h) :
    Carry I P w A B (.app2 .mul (.app2 .mul a b) c) h := fun hd => by
  obtain ⟨d, e⟩ := h₁ ⟨hd.1.1, hd.1.2, hd.2⟩
  exact ⟨d, by simp only [evalF] at e ⊢; rw [← e]; ring⟩

theorem Carry.assoc' (h₁ : Carry I P w A B (.app2 .mul a (.app2 .mul (.app2 .mul b c) d)) h) :
    Carry I P w A B (.app2 .mul (.app2 .mul (.app2 .mul a b) c) d) h := fun hd => by
  obtain ⟨d, e⟩ := h₁ ⟨hd.1.1.1, ⟨hd.1.1.2, hd.1.2⟩, hd.2⟩
  exact ⟨d, by simp only [evalF] at e ⊢; rw [← e]; ring⟩

/-- `x ^ n = y ^ (-n)`. -/
theorem Agree.inv_pow (R : PowerReciprocal P) (hnx : n ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.var x) (.var n)) (.pow (.var x) (.app2 .mul (.int (-1)) (.var n))) := by
  intro h
  have h : P.powDefined v (env n) := by simpa [DefinedF, evalF, hnx] using h
  simpa [DefinedF, evalF, hnx] using R _ _ h

/-- `x ^ n2 = y ^ (-2 n)` where `n2 = 2 n`. -/
theorem Agree.inv_pow_two (R : PowerReciprocal P)
    (hk : CondF I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n))))
    (hnx : n ≠ x := by decide) (hjx : j ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.var x) (.var j)) (.pow (.var x) (.app2 .mul (.int (-2)) (.var n))) := by
  intro h
  have hj : env j = 2 * env n := by simpa [evalF] using hk.2.2
  have h : P.powDefined v (env j) := by simpa [DefinedF, evalF, hjx] using h
  simpa [DefinedF, evalF, hnx, hjx, hj] using R _ _ h

theorem PowerCalc.ne_zero_of_pow_neg_one (K : PowerCalc I P)
    (h : DefinedF I P A (.pow a (.int (-1)))) : evalF I P A a ≠ 0 := by
  obtain ⟨-, -, ⟨-, k, hk, h⟩ | h⟩ := h
  · simp [evalF] at hk
    subst hk
    exact h (by norm_num)
  · exact K.ne_zero _ _ h

/-- `1 / (c x) = y / c`. -/
theorem Agree.inv_mul (K : PowerCalc I P) (hnx : n ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.app2 .mul (.var n) (.var x)) (.int (-1)))
      (.app2 .mul (.var x) (.pow (.var n) (.int (-1)))) := by
  intro h
  have h : (env n ≠ 0 ∧ v ≠ 0) := by
    obtain ⟨-, -, ⟨-, k, hk, h⟩ | h⟩ := h
    · simp [evalF] at hk
      subst hk
      simpa [evalF, hnx] using h (by norm_num)
    · simpa [evalF, hnx] using K.ne_zero _ _ h
  simp [DefinedF, evalF, hnx, h.1, K.pow_neg_one, mul_comm]

/-- `x ^ m = y ^ (-(m + 2)) · x⁻²`. -/
theorem Carry.inv_pow (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) (hv : v ≠ 0)
    (hmx : m ≠ x := by decide) :
    Carry I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.var x) (.var m))
      (.pow (.pow (.var x) (.app2 .add (.var m) (.int 2))) (.int (-1))) := by
  intro h
  have h : P.powDefined v (env m) := by simpa [DefinedF, evalF, hmx] using h
  have h0 := A.ne_zero _ _ h
  obtain ⟨d₁, e₁⟩ := A.mul_int _ _ (-1) h
  obtain ⟨d₂, e₂⟩ := R _ _ (K.shift_defined _ _ (-2) d₁)
  have he : -(env m * ((-1 : ℤ) : 𝕜) + ((-2 : ℤ) : 𝕜)) = env m + 2 := by push_cast; ring
  rw [K.pow_add_int _ _ _ hv, e₁, he] at e₂
  rw [he] at d₂
  simp only [DefinedF, evalF, Expr.closed, Function.update_self, Function.update_of_ne hmx,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, K.pow_neg_one, e₂]
  refine ⟨⟨⟨trivial, ⟨trivial, trivial⟩, .inr d₂⟩, trivial,
    .inl ⟨trivial, -1, by simp, fun _ => ?_⟩⟩, ?_⟩
  · simp [h0, hv]
  · simp only [zpow_neg, zpow_one, mul_inv, inv_inv]
    rw [mul_assoc, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 hv), mul_one]

/-- `1/x = (1/y) · x⁻²`. -/
theorem Carry.inv_one (K : PowerCalc I P) (hv : v ≠ 0) :
    Carry I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.var x) (.int (-1))) (.pow (.var x) (.int (-1))) := by
  intro _
  refine ⟨by simp [DefinedF, evalF, hv], ?_⟩
  simp [evalF, K.pow_neg_one]
  field_simp

/-- `1/D = 1/(y² D) · x⁻²`. -/
theorem Carry.inv_two_mul (K : PowerCalc I P) (hv : v ≠ 0)
    (ha : Agree I P (Function.update env x v) (Function.update env x v⁻¹) a a') :
    Carry I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹)
      (.pow a (.int (-1))) (.pow (.app2 .mul (.pow (.var x) (.int 2)) a') (.int (-1))) := by
  intro h
  have h0 := K.ne_zero_of_pow_neg_one h
  obtain ⟨d, e⟩ := ha h.1
  refine ⟨⟨⟨⟨trivial, trivial, .inl ⟨rfl, 2, by simp [evalF], by simp⟩⟩, d⟩, trivial,
    .inl ⟨rfl, -1, by simp [evalF], fun _ => ?_⟩⟩, ?_⟩
  · simpa [evalF, K.pow_ofNat, hv, e] using h0
  · simp only [evalF, e]
    simp [K.pow_ofNat, K.pow_neg_one, hv]

/-- `x ^ m / D = 1/(y ^ (m + 2) D) · x⁻²`. -/
theorem Carry.inv_pow_mul (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) (hv : v ≠ 0)
    (ha : Agree I P (Function.update env x v) (Function.update env x v⁻¹) a a')
    (hmx : m ≠ x := by decide) :
    Carry I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹)
      (.app2 .mul (.pow (.var x) (.var m)) (.pow a (.int (-1))))
      (.pow (.app2 .mul (.pow (.var x) (.app2 .add (.var m) (.int 2))) a') (.int (-1))) := by
  intro h
  have h0 := K.ne_zero_of_pow_neg_one h.2
  obtain ⟨d, e⟩ := ha h.2.1
  obtain ⟨d', e'⟩ := Carry.inv_pow K A R hv hmx h.1
  have h1 := K.ne_zero_of_pow_neg_one d'
  refine ⟨⟨⟨d'.1, d⟩, trivial, .inl ⟨rfl, -1, by simp [evalF], fun _ => ?_⟩⟩, ?_⟩
  · simp only [evalF, e] at h1 ⊢
    exact mul_ne_zero h1 h0
  · rw [show evalF I P _ (.app2 .mul (.pow (.var x) (.var m)) (.pow a (.int (-1)))) =
      _ * _ from rfl, e']
    simp only [evalF, e, Int.cast_neg, Int.cast_one, K.pow_neg_one, mul_inv]
    ring

theorem Carry.one_mul (ha : Carry I P w A B a a') :
    Carry I P w A B a (.app2 .mul (.int 1) a') := fun h => by
  obtain ⟨d, e⟩ := ha h
  exact ⟨⟨trivial, d⟩, by simpa [evalF] using e⟩

theorem Carry.right_comm (hb : Agree I P A B b b') (h₁ : Carry I P w A B (.app2 .mul a c) d) :
    Carry I P w A B (.app2 .mul (.app2 .mul a b) c) (.app2 .mul b' d) := fun h => by
  obtain ⟨d, e⟩ := hb h.1.2
  obtain ⟨d', e'⟩ := h₁ ⟨h.1.1, h.2⟩
  refine ⟨⟨d, d'⟩, ?_⟩
  simp only [evalF, e] at e' ⊢
  linear_combination evalF I P A b * e'

/-- `K = K · y⁻² · x⁻²`. -/
theorem Carry.inv_two (K : PowerCalc I P) (hv : v ≠ 0)
    (ha : Agree I P (Function.update env x v) (Function.update env x v⁻¹) a a') :
    Carry I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹) a
      (.app2 .mul a' (.pow (.pow (.var x) (.int 2)) (.int (-1)))) := by
  intro h
  obtain ⟨d, e⟩ := ha h
  refine ⟨⟨d, ⟨⟨trivial, trivial, .inl ⟨rfl, 2, by simp [evalF], by simp⟩⟩, trivial,
    .inl ⟨rfl, -1, by simp [evalF], fun _ => ?_⟩⟩⟩, ?_⟩
  · simpa [evalF, K.pow_ofNat] using hv
  · simp only [evalF, e]
    simp [K.pow_ofNat, K.pow_neg_one, hv]

/-- `∫ F dx = -(∫ H dy)[y = 1/x]`, where `F = H(1/x) · x⁻²`. -/
theorem antiderivSubstHoldsF_reciprocal [CompleteSpace 𝕜] (K : PowerCalc I P) {x N : String}
    {cs : List Cond} {F H g : Expr}
    (hg : g = .pow (.var x) (.int (-1)) ∨ g = .app2 .mul (.int 1) (.pow (.var x) (.int (-1))))
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ v,
      DefinedF I P (Function.update env x v) F → v ≠ 0 ∧ Carry I P (v ^ 2)⁻¹
        (Function.update env x v) (Function.update env x v⁻¹) F H)
    (hNx : N ≠ x := by decide) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul (.int (-1)) (.var N)) [(N, H)] [(N, g)] := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hd => ⟨-1, -(t ^ 2)⁻¹, ?_⟩
  have he : ∀ v, evalF I P (Function.update env x v) g = v⁻¹ := fun v => by
    obtain rfl | rfl := hg <;> simp [evalF, K.pow_neg_one]
  have h0 : ∀ v, v ≠ 0 → DefinedF I P (Function.update env x v) g := fun v hv => by
    obtain rfl | rfl := hg <;> simp [DefinedF, evalF, hv]
  have ht := (h env hcs t hd.self_of_nhds).1
  simp only [he]
  refine ⟨hd.mono fun v hv => h0 v (h env hcs v hv).1, hasStrictDerivAt_inv ht,
    neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ ht)),
    hd.mono fun v hv => ((h env hcs v hv).2 hv).1, ?_, fun Φ v => ?_⟩
  · rw [((h env hcs t hd.self_of_nhds).2 hd.self_of_nhds).2]
    ring
  · simp [DefinedF, evalF, substEnvF, substAtF, hNx, he]

/-- A power with a variable exponent is defined only at a nonzero base. -/
theorem PowerCalc.ne_zero_of_occurs (K : PowerCalc I P) (n : String)
    (ho : (Expr.pow (.var x) (.var n)).occurs f = true)
    (h : DefinedF I P (Function.update env x v) f) : v ≠ 0 := by
  have h := (definedF_of_occurs rfl f ho).1 h
  simp only [DefinedF, Expr.closed, Bool.false_eq_true, false_and, false_or] at h
  simpa [evalF] using K.ne_zero _ _ h.2.2

theorem PowerCalc.ne_zero_of_inv (K : PowerCalc I P)
    (ho : (Expr.pow (.var x) (.int (-1))).occurs f = true)
    (h : DefinedF I P (Function.update env x v) f) : v ≠ 0 := by
  obtain ⟨-, -, ⟨-, k, hk, h⟩ | h⟩ := (definedF_of_occurs rfl f ho).1 h
  · simp [evalF] at hk
    subst hk
    simpa [evalF] using h (by norm_num)
  · simpa [evalF] using K.ne_zero _ _ h

end OSR.FractionalPower
