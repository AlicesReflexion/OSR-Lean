module

public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Linear combinations of integrals: isolated zeros

`OSR.Toolkit.LinearCombination` compares the integrand and the result at one point.  Where a
square root of the integrand is `0`, a result that divides by it has no value.  Such a point does
not matter if the radicand changes sign there, since the integrand is then not defined near it; it
is a point that the rule must leave out (`CRule.excluded`) otherwise.

* `Laws.linear_near`: the rule holds if, wherever the integrand is defined near `x` and the
  excluded expressions are not `0` there, the result has the right value at `x`.
* `NearLaws.radicand`: a radicand with a nonzero derivative at each of its zeros has no zero at a
  point near which its square root is defined; the forms for `a + b x`, `a + b x ^ n`, and
  `a + b x + c x ^ 2` follow.
* `NearLaws.scale` and `NearLaws.conj`: a power of `e u`, for a positive constant `e`, and of a
  product `u v`, for `u = α (1 + w)` and `v = β (1 - w)` with positive `α` and `β`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The expressions `es` have values, and none is `0`. -/
def Away (I : Interp 𝕜) (P : PowerExt I) (ρ : String → 𝕜) : List Expr → Prop
  | [] => True
  | e :: es => (Dom I P ρ e ∧ val I P ρ e ≠ 0) ∧ Away I P ρ es

theorem Laws.read_away (L : Laws I P) (ρ : String → 𝕜) (F : Expr) (es : List Expr) :
    DefinedF I P ρ (away F es) → Dom I P ρ F ∧ Away I P ρ es := by
  rw [definedF_away]
  refine fun h => ⟨(L.read _ _).2.1 h.1, ?_⟩
  obtain ⟨-, h⟩ := h
  induction es with
  | nil => trivial
  | cons e es ih =>
    exact ⟨⟨(L.read _ _).2.1 (h e (by simp)).1, (L.read ρ e).1 ▸ (h e (by simp)).2⟩,
      ih fun d hd => h d (by simp [hd])⟩

/-- `Laws.linear`, with the integrand defined near the point, and away from the zeros of `es`. -/
theorem Laws.linear_near (L : Laws I P) (es : List Expr) {cs : List Cond} {F G : Expr}
    {ints : List (String × Expr)} (hG : linearIn "x" (ints.map (·.1)) G = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      (∀ᶠ y in 𝓝 x, Dom I P (Function.update env "x" y) F ∧
        Away I P (Function.update env "x" y) es) →
        Doms I P (Function.update env "x" x) ints ∧
          Dom I P (withHoles I P (Function.update env "x" x) env ints) G ∧
            val I P (withHoles I P (Function.update env "x" x) env ints) G =
              val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs (away F es) G ints := by
  intro env hc t hF
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hd : ∀ (x : 𝕜) (is : List (String × Expr)), Doms I P (Function.update env "x" x) is →
      ∀ i ∈ is, DefinedF I P (Function.update env "x" x) i.2 := by
    intro x is
    induction is with
    | nil => simp
    | cons i is ih =>
      intro h j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact (L.read _ _).2.2 h.1
      · exact ih h.2 j hj
  have hw : ∀ (is : List (String × Expr)) (w : String → 𝕜),
      (∀ i ∈ is, w i.1 = evalF I P (Function.update env "x" t) i.2) →
        holeEnv env (is.map (·.1)) w = withHoles I P (Function.update env "x" t) env is := by
    intro is w
    induction is with
    | nil => intro _; funext n; simp [holeEnv, withHoles]
    | cons i is ih =>
      intro h
      funext n
      have h1 := congrFun (ih fun j hj => h j (by simp [hj])) n
      simp only [withHoles, ← h1, holeEnv, List.map_cons, List.mem_cons]
      by_cases hn : n = i.1
      · simp [hn, h i (by simp), (L.read _ _).1]
      · simp only [hn, false_or, ite_false]
  have key := hF.eventually_nhds.mono fun x hx =>
    h env (hc' cs hc) x (hx.mono fun y hy => L.read_away _ _ _ hy)
  refine ⟨fun i hi => key.mono fun x hx => hd x ints hx.1 i hi, fun Φ hΦ => ?_⟩
  obtain ⟨-, h2, h3⟩ := key.self_of_nhds
  have hΦ' : ∀ n ∈ ints.map (·.1), HasDerivAt (Φ n) (deriv (Φ n) t) t := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact (hΦ i hi).differentiableAt.hasDerivAt
  obtain ⟨h4, h5⟩ := linearIn_deriv (I := I) (P := P) env Φ _ t hΦ' G hG
  rw [hw ints (fun n => deriv (Φ n) t) fun i hi => (hΦ i hi).deriv] at h4 h5
  refine ⟨Eventually.of_forall fun v => (h5 v).2 ((L.read _ _).2.2 h2), ?_⟩
  rw [evalF_away, (L.read _ F).1, ← h3, ← (L.read _ G).1]
  exact h4

/-- The laws for powers of products and for radicands near a point. -/
structure NearLaws (I : Interp 𝕜) (P : PowerExt I) : Prop extends Laws I P where
  scale : ∀ e u p : 𝕜, ((∃ k : ℤ, p = k) ∨ I.lt 0 e) → P.powDefined (e * u) p →
    P.powDefined e p ∧ P.powDefined u p ∧ P.pow (e * u) p = P.pow e p * P.pow u p
  scale_mul : ∀ e u p : 𝕜, ((∃ k : ℤ, p = k) ∨ I.lt 0 e) → e ≠ 0 → P.powDefined u p →
    P.powDefined (e * u) p
  conj : ∀ u v α β p : 𝕜, ((∃ k : ℤ, p = k) ∨ (I.lt 0 α ∧ I.lt 0 β)) →
    u * β + v * α = 2 * α * β →
    (P.powDefined (u * v) p ↔ P.powDefined u p ∧ P.powDefined v p) ∧
      (P.powDefined (u * v) p → P.pow (u * v) p = P.pow u p * P.pow v p)
  radicand : ∀ (f : 𝕜 → 𝕜) (f' t : 𝕜), HasStrictDerivAt f f' t →
    (∀ᶠ y in 𝓝 t, I.rootDefined (f y) 2) → (f t = 0 → f' ≠ 0) → f t ≠ 0
  root_lt : ∀ u, I.lt 0 u → I.lt 0 (I.root u 2)
  lt_mul : ∀ u v, I.lt 0 u → I.lt 0 v → I.lt 0 (u * v)
  lt_inv : ∀ u, I.lt 0 u → I.lt 0 u⁻¹
  lt_neg : ∀ u, I.lt u 0 → I.lt 0 (-u)
  lt_nat : ∀ n : ℕ, n ≠ 0 → I.lt 0 (n : 𝕜)

theorem NearLaws.real : NearLaws Interp.real PowerExt.real where
  toLaws := Laws.real
  scale e u p h hu := by
    have hd : PowerExt.real.powDefined u p := by
      rcases hu with hu | ⟨hu, k, hk⟩
      · rcases h with ⟨k, hk⟩ | he
        · exact Or.inr ⟨right_ne_zero_of_mul hu.ne', k, hk⟩
        · exact Or.inl ((mul_pos_iff_of_pos_left he).1 hu)
      · exact Or.inr ⟨right_ne_zero_of_mul hu, k, hk⟩
    exact ⟨(PowerAlg.real.mul_base e u p h hu hd).1, hd, (PowerAlg.real.mul_base e u p h hu hd).2⟩
  scale_mul e u p h he hu := by
    rcases hu with hu | ⟨hu, k, hk⟩
    · rcases h with ⟨k, hk⟩ | he'
      · exact Or.inr ⟨mul_ne_zero he hu.ne', k, hk⟩
      · exact Or.inl (mul_pos he' hu)
    · exact Or.inr ⟨mul_ne_zero he hu, k, hk⟩
  conj u v α β p h huv := by
    have int : ∀ k : ℤ, p = k → (PowerExt.real.powDefined (u * v) p ↔
        PowerExt.real.powDefined u p ∧ PowerExt.real.powDefined v p) ∧
        (PowerExt.real.powDefined (u * v) p →
          PowerExt.real.pow (u * v) p = PowerExt.real.pow u p * PowerExt.real.pow v p) := by
      rintro k rfl
      have hd : ∀ w : ℝ, PowerExt.real.powDefined w (k : ℝ) ↔ w ≠ 0 := fun w =>
        ⟨fun h => h.elim ne_of_gt fun h => h.1, fun h => Or.inr ⟨h, k, rfl⟩⟩
      refine ⟨by rw [hd, hd, hd, mul_ne_zero_iff], fun _ => ?_⟩
      change (u * v) ^ (k : ℝ) = u ^ (k : ℝ) * v ^ (k : ℝ)
      simp only [Real.rpow_intCast, mul_zpow]
    rcases h with ⟨k, hk⟩ | ⟨ha, hb⟩
    · exact int k hk
    · by_cases hp : ∃ k : ℤ, p = k
      · exact int _ hp.choose_spec
      · have hd : ∀ w : ℝ, PowerExt.real.powDefined w p ↔ 0 < w := fun w =>
          ⟨fun h => h.elim id fun ⟨_, k, hk⟩ => (hp ⟨k, hk⟩).elim, Or.inl⟩
        have ha : 0 < α := ha
        have hb : 0 < β := hb
        have hs : 0 < u * v → 0 < u ∧ 0 < v := fun h => by
          rcases mul_pos_iff.1 h with h | ⟨h1, h2⟩
          · exact h
          · nlinarith [mul_pos ha hb, mul_neg_of_neg_of_pos h1 hb, mul_neg_of_neg_of_pos h2 ha]
        rw [hd, hd, hd]
        exact ⟨⟨hs, fun h => mul_pos h.1 h.2⟩,
          fun h => Real.mul_rpow (hs h).1.le (hs h).2.le⟩
  radicand f f' t hf hd hf' h0 := by
    refine hf' h0 (IsLocalMin.hasDerivAt_eq_zero ?_ hf.hasDerivAt)
    exact hd.mono fun y hy => h0 ▸ hy.2
  root_lt _ h := Real.sqrt_pos.2 h
  lt_mul _ _ := mul_pos
  lt_inv _ := inv_pos.2
  lt_neg _ := neg_pos.2
  lt_nat _ h := Nat.cast_pos.2 (Nat.pos_of_ne_zero h)

private theorem lt_zero_iff {z : ℂ} : Interp.complex.lt 0 z ↔ ∃ r : ℝ, 0 < r ∧ z = r := by
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨z.re, by simpa using h2, Complex.ext rfl (by simpa using h1)⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Complex.zero_im, Complex.ofReal_im r, by simpa using hr⟩

private theorem mul_mem_slitPlane {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (r : ℂ) * z ∈ Complex.slitPlane ↔ z ∈ Complex.slitPlane := by
  simp [Complex.mem_slitPlane_iff, hr, hr.ne']

/-- `1 + w` and `1 - w` lie on opposite sides of the real axis. -/
private theorem conj_mem {w : ℂ} : (1 + w) * (1 - w) ∈ Complex.slitPlane ↔
    1 + w ∈ Complex.slitPlane ∧ 1 - w ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_add,
    zero_sub]
  by_cases h : w.im = 0
  · simp only [h, mul_zero, neg_zero, sub_zero, zero_mul, add_zero, ne_eq, not_true_eq_false,
      or_false]
    constructor
    · intro h1
      rcases mul_pos_iff.1 h1 with h | h
      · exact h
      · linarith [h.1, h.2]
    · exact fun h => mul_pos h.1 h.2
  · simp only [neg_eq_zero, h, ne_eq, not_false_eq_true, or_true, and_self, iff_true]
    by_cases h2 : w.re = 0
    · left
      simp only [h2]
      nlinarith [mul_self_pos.2 h]
    · right
      intro h3
      apply mul_ne_zero h h2
      nlinarith

private theorem conj_arg {w : ℂ} (h1 : 1 + w ∈ Complex.slitPlane)
    (h2 : 1 - w ∈ Complex.slitPlane) :
    (1 + w).arg + (1 - w).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
  have a1 := Complex.arg_mem_Ioc (1 + w)
  have a2 := Complex.arg_mem_Ioc (1 - w)
  have n1 := Complex.slitPlane_arg_ne_pi h1
  have n2 := Complex.slitPlane_arg_ne_pi h2
  have l1 := lt_of_le_of_ne a1.2 n1
  have l2 := lt_of_le_of_ne a2.2 n2
  rcases le_or_gt 0 w.im with h | h
  · have b1 : 0 ≤ (1 + w).arg := Complex.arg_nonneg_iff.2 (by simpa using h)
    have b2 : (1 - w).arg ≤ 0 := by
      rcases h.eq_or_lt with h | h
      · have : 0 < (1 - w).re := by
          rcases Complex.mem_slitPlane_iff.1 h2 with h' | h'
          · exact h'
          · simp [← h] at h'
        exact (Complex.arg_eq_zero_iff.2 ⟨this.le, by simp [← h]⟩).le
      · exact (Complex.arg_neg_iff.2 (by simpa using h)).le
    exact ⟨by linarith [a2.1], by linarith [a1.2]⟩
  · have b1 : (1 + w).arg < 0 := Complex.arg_neg_iff.2 (by simpa using h)
    have b2 : 0 ≤ (1 - w).arg := Complex.arg_nonneg_iff.2 (by simpa using h.le)
    exact ⟨by linarith [a1.1], by linarith [a2.2]⟩

theorem NearLaws.complex : NearLaws Interp.complex PowerExt.complex where
  toLaws := Laws.complex
  scale e u p h hu := by
    have hd : PowerExt.complex.powDefined u p := by
      rcases hu with hu | ⟨hu, k, hk⟩
      · rcases h with ⟨k, hk⟩ | he
        · exact Or.inr ⟨right_ne_zero_of_mul (Complex.slitPlane_ne_zero hu), k, hk⟩
        · obtain ⟨r, hr, rfl⟩ := lt_zero_iff.1 he
          exact Or.inl ((mul_mem_slitPlane hr u).1 hu)
      · exact Or.inr ⟨right_ne_zero_of_mul hu, k, hk⟩
    exact ⟨(PowerAlg.complex.mul_base e u p h hu hd).1, hd,
      (PowerAlg.complex.mul_base e u p h hu hd).2⟩
  scale_mul e u p h he hu := by
    rcases hu with hu | ⟨hu, k, hk⟩
    · rcases h with ⟨k, hk⟩ | he'
      · exact Or.inr ⟨mul_ne_zero he (Complex.slitPlane_ne_zero hu), k, hk⟩
      · obtain ⟨r, hr, rfl⟩ := lt_zero_iff.1 he'
        exact Or.inl ((mul_mem_slitPlane hr u).2 hu)
    · exact Or.inr ⟨mul_ne_zero he hu, k, hk⟩
  conj u v α β p h huv := by
    have int : ∀ k : ℤ, p = k → (PowerExt.complex.powDefined (u * v) p ↔
        PowerExt.complex.powDefined u p ∧ PowerExt.complex.powDefined v p) ∧
        (PowerExt.complex.powDefined (u * v) p →
          PowerExt.complex.pow (u * v) p =
            PowerExt.complex.pow u p * PowerExt.complex.pow v p) := by
      rintro k rfl
      have hd : ∀ w : ℂ, PowerExt.complex.powDefined w (k : ℂ) ↔ w ≠ 0 := fun w =>
        ⟨fun h => h.elim Complex.slitPlane_ne_zero fun h => h.1, fun h => Or.inr ⟨h, k, rfl⟩⟩
      refine ⟨by rw [hd, hd, hd, mul_ne_zero_iff], fun _ => ?_⟩
      change (u * v) ^ (k : ℂ) = u ^ (k : ℂ) * v ^ (k : ℂ)
      simp only [Complex.cpow_intCast, mul_zpow]
    rcases h with ⟨k, hk⟩ | ⟨ha, hb⟩
    · exact int k hk
    by_cases hp : ∃ k : ℤ, p = k
    · exact int _ hp.choose_spec
    have hd : ∀ w : ℂ, PowerExt.complex.powDefined w p ↔ w ∈ Complex.slitPlane := fun w =>
      ⟨fun h => h.elim id fun ⟨_, k, hk⟩ => (hp ⟨k, hk⟩).elim, Or.inl⟩
    clear int
    obtain ⟨a, ha', rfl⟩ := lt_zero_iff.1 ha
    obtain ⟨b, hb', rfl⟩ := lt_zero_iff.1 hb
    clear ha hb
    rename' ha' => ha, hb' => hb
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    obtain ⟨w, hw⟩ : ∃ w, w = u / a - 1 := ⟨_, rfl⟩
    obtain rfl : u = a * (1 + w) := by rw [hw]; field_simp; ring
    obtain rfl : v = b * (1 - w) := by
      apply mul_right_cancel₀ ha0
      linear_combination huv
    have hs : (a : ℂ) * (1 + w) * (b * (1 - w)) = ((a * b : ℝ) : ℂ) * ((1 + w) * (1 - w)) := by
      push_cast; ring
    rw [hd, hd, hd, hs, mul_mem_slitPlane (mul_pos ha hb), mul_mem_slitPlane ha,
      mul_mem_slitPlane hb]
    refine ⟨conj_mem, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := conj_mem.1 h
    have n1 := mul_ne_zero ha0 (Complex.slitPlane_ne_zero h1)
    have n2 := mul_ne_zero hb0 (Complex.slitPlane_ne_zero h2)
    have hl := (Complex.log_mul_eq_add_log_iff n1 n2).2 (by
      rw [Complex.arg_real_mul _ ha, Complex.arg_real_mul _ hb]
      exact conj_arg h1 h2)
    rw [← hs]
    change (_ * _) ^ p = _ ^ p * _ ^ p
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero n1 n2), Complex.cpow_def_of_ne_zero n1,
      Complex.cpow_def_of_ne_zero n2, hl, add_mul, Complex.exp_add]
  radicand f f' t hf hd hf' h0 := by
    have hz : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Complex.slitPlane ∨ z = 0 := by
      have h1 := hf.map_nhds_eq (hf' h0)
      rw [h0] at h1
      rw [← h1]
      exact Filter.eventually_map.2 (hd.mono fun y hy => hy.2)
    obtain ⟨ε, hε, hz⟩ := Metric.eventually_nhds_iff.1 hz
    have h1 := hz (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases h1 with h1 | h1
    · rw [Complex.ofReal_mem_slitPlane] at h1
      linarith
    · have : -(ε / 2) = 0 := by exact_mod_cast h1
      linarith
  root_lt u h := by
    obtain ⟨r, hr, rfl⟩ := lt_zero_iff.1 h
    refine lt_zero_iff.2 ⟨r ^ (2⁻¹ : ℝ), Real.rpow_pos_of_pos hr _, ?_⟩
    rw [Complex.ofReal_cpow hr.le]
    push_cast
    rfl
  lt_mul u v hu hv := by
    obtain ⟨r, hr, rfl⟩ := lt_zero_iff.1 hu
    obtain ⟨s, hs, rfl⟩ := lt_zero_iff.1 hv
    exact lt_zero_iff.2 ⟨r * s, mul_pos hr hs, by push_cast; rfl⟩
  lt_inv u hu := by
    obtain ⟨r, hr, rfl⟩ := lt_zero_iff.1 hu
    exact lt_zero_iff.2 ⟨r⁻¹, inv_pos.2 hr, by push_cast; rfl⟩
  lt_neg u hu := by
    obtain ⟨h1, -, h2⟩ : u.im = 0 ∧ (0 : ℂ).im = 0 ∧ u.re < (0 : ℂ).re := hu
    exact ⟨rfl, by simp [h1], by simpa using h2⟩
  lt_nat n h := lt_zero_iff.2 ⟨n, Nat.cast_pos.2 (Nat.pos_of_ne_zero h), by push_cast; rfl⟩

theorem NearLaws.realWith (E : Ext ℝ) :
    NearLaws (Interp.real.withExt E) (PowerExt.realWith E) :=
  let L := NearLaws.real
  ⟨Laws.realWith E, L.scale, L.scale_mul, L.conj, L.radicand, L.root_lt, L.lt_mul, L.lt_inv,
    L.lt_neg, L.lt_nat⟩

theorem NearLaws.complexWith (E : Ext ℂ) :
    NearLaws (Interp.complex.withExt E) (PowerExt.complexWith E) :=
  let L := NearLaws.complex
  ⟨Laws.complexWith E, L.scale, L.scale_mul, L.conj, L.radicand, L.root_lt, L.lt_mul, L.lt_inv,
    L.lt_neg, L.lt_nat⟩

theorem NearLaws.lt_ofNat (L : NearLaws I P) (n : ℕ) [n.AtLeastTwo] :
    I.lt 0 (OfNat.ofNat n : 𝕜) := by
  have h := L.lt_nat (OfNat.ofNat n) (OfNat.ofNat_ne_zero n)
  rwa [Nat.cast_ofNat] at h

theorem NearLaws.root_ofNat (L : NearLaws I P) (n : ℕ) [n.AtLeastTwo] :
    I.rootDefined (OfNat.ofNat n : 𝕜) 2 := (L.root_of_pos _ (L.lt_ofNat n)).1

/-- A power of the inverse of a positive base. -/
theorem NearLaws.pow_inv_base (L : NearLaws I P) {e p : 𝕜} (he : I.lt 0 e)
    (h : P.powDefined e p) : P.powDefined e⁻¹ p ∧ P.pow e⁻¹ p = (P.pow e p)⁻¹ := by
  have he0 := (L.root_of_pos e he).2
  have hi := L.lt_inv e he
  have h1 := L.scale_mul e⁻¹ e p (.inr hi) (inv_ne_zero he0) h
  obtain ⟨h2, -, h3⟩ := L.scale e⁻¹ e p (.inr hi) h1
  rw [inv_mul_cancel₀ he0] at h1 h3
  have h4 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h5 := (L.scale 1 1 p (.inr h4) (by rwa [one_mul])).2.2
  rw [one_mul] at h5
  rw [mul_left_cancel₀ (L.pow_ne h1) (h5.symm.trans (mul_one _).symm)] at h3
  exact ⟨h2, eq_inv_of_mul_eq_one_left h3.symm⟩

/-- `NearLaws.scale` for square roots. -/
theorem NearLaws.root_scale [CharZero 𝕜] (L : NearLaws I P) (e u : 𝕜) (he : I.lt 0 e)
    (h : I.rootDefined (e * u) 2) :
    I.rootDefined u 2 ∧ I.root (e * u) 2 = I.root e 2 * I.root u 2 := by
  have h0 : I.root (0 : 𝕜) 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  by_cases hu : u = 0
  · subst hu
    exact ⟨L.root_zero, by rw [mul_zero, h0, mul_zero]⟩
  · have he0 := (L.root_of_pos e he).2
    have h1 := L.scale e u 2⁻¹ (Or.inr he) (L.root_pow _ _ h (mul_ne_zero he0 hu))
    refine ⟨L.root_of_half u _ 1 h1.2.1 (by norm_num [← two_mul]), ?_⟩
    rw [← L.pow_half _ (mul_ne_zero he0 hu), h1.2.2, L.pow_half _ he0, L.pow_half _ hu]

/-- `NearLaws.conj` for square roots. -/
theorem NearLaws.root_conj [CharZero 𝕜] (L : NearLaws I P) (u v α β : 𝕜) (hα : I.lt 0 α)
    (hβ : I.lt 0 β) (huv : u * β + v * α = 2 * α * β) :
    (I.rootDefined (u * v) 2 ↔ I.rootDefined u 2 ∧ I.rootDefined v 2) ∧
      (I.rootDefined (u * v) 2 → I.root (u * v) 2 = I.root u 2 * I.root v 2) := by
  have h0 : I.root (0 : 𝕜) 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  have a0 := (L.root_of_pos α hα).2
  have b0 := (L.root_of_pos β hβ).2
  have hh : (2⁻¹ : 𝕜) + 2⁻¹ = ((1 : ℤ) : 𝕜) := by norm_num [← two_mul]
  by_cases hu : u = 0
  · subst hu
    have hv : v = 2 * β := mul_right_cancel₀ a0 (by linear_combination huv)
    have h2 : I.lt 0 (2 : 𝕜) := by simpa using L.lt_nat 2 two_ne_zero
    rw [zero_mul, h0, zero_mul, hv]
    exact ⟨⟨fun _ => ⟨L.root_zero, (L.root_of_pos _ (L.lt_mul _ _ h2 hβ)).1⟩, fun h => h.1⟩,
      fun _ => rfl⟩
  by_cases hv : v = 0
  · subst hv
    have hu : u = 2 * α := mul_right_cancel₀ b0 (by linear_combination huv)
    have h2 : I.lt 0 (2 : 𝕜) := by simpa using L.lt_nat 2 two_ne_zero
    rw [mul_zero, h0, mul_zero, hu]
    exact ⟨⟨fun _ => ⟨(L.root_of_pos _ (L.lt_mul _ _ h2 hα)).1, L.root_zero⟩, fun h => h.2⟩,
      fun _ => rfl⟩
  have huv0 := mul_ne_zero hu hv
  obtain ⟨h1, h2⟩ := L.conj u v α β 2⁻¹ (Or.inr ⟨hα, hβ⟩) huv
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨h3, h4⟩ := h1.1 (L.root_pow _ _ h huv0)
    exact ⟨L.root_of_half _ _ 1 h3 hh, L.root_of_half _ _ 1 h4 hh⟩
  · exact L.root_of_half _ _ 1 (h1.2 ⟨L.root_pow _ _ h.1 hu, L.root_pow _ _ h.2 hv⟩) hh
  · rw [← L.pow_half _ huv0, h2 (L.root_pow _ _ h huv0), L.pow_half _ hu, L.pow_half _ hv]

/-- The square root of the square of a positive value. -/
theorem NearLaws.root_mul_self [CharZero 𝕜] (L : NearLaws I P) {r : 𝕜} (h : I.lt 0 r) :
    I.root (r * r) 2 = r := by
  have h1 := (L.root_of_pos r h).1
  have h2 := L.root_conj r r r r h h (by ring)
  rw [h2.2 (h2.1.2 ⟨h1, h1⟩), ← pow_two, L.root_sq r h1]

/-! ### Excluded points -/

/-- The zeros of an expression `e` are isolated. -/
theorem Laws.isolated (L : Laws I P) {cs : List Cond} {F e : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      (∀ᶠ y in 𝓝 x, Dom I P (Function.update env "x" y) F) →
        ∀ᶠ y in 𝓝[≠] x, Dom I P (Function.update env "x" y) e ∧
          val I P (Function.update env "x" y) e ≠ 0) :
    ExcludedIsolatedF I P "x" cs F [e] := by
  intro env hc t hF d hd
  obtain rfl := List.mem_singleton.1 hd
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  exact (h env (hc' cs hc) t (hF.mono fun y hy => (L.read _ _).2.1 hy)).mono fun y hy =>
    ⟨(L.read _ _).2.2 hy.1, (L.read _ d).1 ▸ hy.2⟩

/-- `a + b x + c x ^ 2` with `c ≠ 0` has no zero near `t`, except possibly `t`. -/
theorem eventually_ne_zero_quadratic (a b : 𝕜) {c : 𝕜} (hc : c ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, a + b * v + c * v ^ 2 ≠ 0 := by
  have hv : ∀ᶠ v in 𝓝[≠] t, v ≠ t := self_mem_nhdsWithin
  by_cases h : a + b * t + c * t ^ 2 = 0
  · filter_upwards [hv, eventually_ne_zero_linear (b + c * t) hc t] with v h1 h2 h3
    exact mul_ne_zero (sub_ne_zero.2 h1) h2 (by linear_combination h3 - h)
  · have hf : ContinuousAt (fun v => a + b * v + c * v ^ 2) t := by fun_prop
    exact (hf.eventually_ne h).filter_mono nhdsWithin_le_nhds

/-- `a + b x ^ n` with `b ≠ 0` and `n ≠ 0` has no zero near `t`, except possibly `t`. -/
theorem Laws.eventually_ne_zero_pow (L : Laws I P) (a : 𝕜) {b n t : 𝕜} (hb : b ≠ 0) (hn : n ≠ 0)
    (hp : P.powDefined t n) : ∀ᶠ v in 𝓝[≠] t, a + b * P.pow v n ≠ 0 :=
  eventually_ne_zero_of_hasDerivAt (((L.pow.hasDerivAt_var hp).const_mul b).const_add a) fun _ =>
    mul_ne_zero hb (div_ne_zero (mul_ne_zero hn (L.pow_ne hp)) (L.pow.ne_zero _ _ hp))

/-! ### Radicands near a point -/

namespace NearLaws

variable {f : 𝕜 → 𝕜} {a b c t : 𝕜}

theorem radicand_linear (L : NearLaws I P) (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (f y) 2)
    (hf : ∀ y, f y = a + b * y) (hb : b ≠ 0) : f t ≠ 0 := by
  obtain rfl : f = fun y => a + b * y := funext hf
  exact L.radicand _ _ t (((hasStrictDerivAt_id t).const_mul b).const_add a) hd
    fun _ => by simpa using hb

/-- `a + b x ^ n` with `a ≠ 0` and `b ≠ 0`. -/
theorem radicand_pow [CharZero 𝕜] (L : NearLaws I P) (n : ℕ)
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (f y) 2) (hf : ∀ y, f y = a + b * y ^ (n + 1)) (ha : a ≠ 0)
    (hb : b ≠ 0) : f t ≠ 0 := by
  obtain rfl : f = fun y => a + b * y ^ (n + 1) := funext hf
  refine L.radicand _ _ t (((hasStrictDerivAt_pow (n + 1) t).const_mul b).const_add a) hd
    fun h0 => ?_
  have ht : t ≠ 0 := by
    rintro rfl
    exact ha (by simpa using h0)
  exact mul_ne_zero hb (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero) (pow_ne_zero _ ht))

/-- `a + b x + c x ^ 2` with a nonzero discriminant. -/
theorem radicand_quadratic (L : NearLaws I P) (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (f y) 2)
    (hf : ∀ y, f y = a + b * y + c * y ^ 2) (hD : b ^ 2 - 4 * a * c ≠ 0) : f t ≠ 0 := by
  obtain rfl : f = fun y => a + b * y + c * y ^ 2 := funext hf
  refine L.radicand _ _ t ((((hasStrictDerivAt_id t).const_mul b).const_add a).add
    ((hasStrictDerivAt_pow 2 t).const_mul c)) hd fun h0 h1 => hD ?_
  have h1 : b + 2 * c * t = 0 := by simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  have h0 : a + b * t + c * t ^ 2 = 0 := h0
  linear_combination (b + 2 * c * t) * h1 - 4 * c * h0

/-- `a + b x ^ 2 + c x ^ 4` with `a ≠ 0` and a nonzero discriminant. -/
theorem radicand_quartic [CharZero 𝕜] (L : NearLaws I P)
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (f y) 2) (hf : ∀ y, f y = a + b * y ^ 2 + c * y ^ 4)
    (ha : a ≠ 0) (hD : b ^ 2 - 4 * a * c ≠ 0) : f t ≠ 0 := by
  obtain rfl : f = fun y => a + b * y ^ 2 + c * y ^ 4 := funext hf
  refine L.radicand _ _ t ((((hasStrictDerivAt_pow 2 t).const_mul b).const_add a).add
    ((hasStrictDerivAt_pow 4 t).const_mul c)) hd fun h0 h1 => ?_
  have ht : t ≠ 0 := by
    rintro rfl
    exact ha (by simpa using h0)
  have h1 : 2 * t * (b + 2 * c * t ^ 2) = 0 := by
    refine Eq.trans ?_ h1
    push_cast
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero ht)
  have h0 : a + b * t ^ 2 + c * t ^ 4 = 0 := h0
  exact hD (by linear_combination (b + 2 * c * t ^ 2) * h2 - 4 * c * h0)

end NearLaws

end OSR.Toolkit
