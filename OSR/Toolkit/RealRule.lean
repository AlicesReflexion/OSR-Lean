module

public import OSR.Toolkit.LocalFactor

@[expose] public section

/-!
# Substitution rules over ℝ, one point at a time

`antiderivSubstHoldsF_const` is for a rule whose factor is a constant `C`, although Rubi writes it
as a function of `x`. The other lemmas turn the parts of a rule over ℝ into statements about
Mathlib's functions, for `simp only`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `∫ F dx = κ (∫ H dy)[y = g]`, if `κ` has the value `C` where `F` is defined. -/
theorem antiderivSubstHoldsF_const {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {x N : String} {cs : List Cond} {F H g κe : Expr} (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ (C : 𝕜) (y : 𝕜 → 𝕜), ∀ v : 𝕜,
      DefinedF I P (Function.update env x v) F →
        (DefinedF I P (Function.update env x v) g ∧ evalF I P (Function.update env x v) g = y v) ∧
        (∀ E, Off env E x N → E x = v → DefinedF I P E κe ∧ evalF I P E κe = C) ∧
        DefinedF I P (Function.update env x (y v)) H ∧
        ∃ y', HasStrictDerivAt y y' v ∧ y' ≠ 0 ∧ evalF I P (Function.update env x v) F =
          C * (evalF I P (Function.update env x (y v)) H * y')) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] :=
  antiderivSubstHoldsF_local hN fun env hc =>
    let ⟨C, y, h⟩ := h env hc
    ⟨fun _ => C, y, fun _ hF => ⟨.of_forall fun _ => rfl, hF.mono h⟩⟩

/-- `antiderivSubstHoldsF_const` with `F` defined near the point. -/
theorem antiderivSubstHoldsF_near {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {x N : String} {cs : List Cond} {F H g κe : Expr} (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ (C : 𝕜) (y : 𝕜 → 𝕜), ∀ v : 𝕜,
      (∀ᶠ w in 𝓝 v, DefinedF I P (Function.update env x w) F) →
        (DefinedF I P (Function.update env x v) g ∧ evalF I P (Function.update env x v) g = y v) ∧
        (∀ E, Off env E x N → E x = v → DefinedF I P E κe ∧ evalF I P E κe = C) ∧
        DefinedF I P (Function.update env x (y v)) H ∧
        ∃ y', HasStrictDerivAt y y' v ∧ y' ≠ 0 ∧ evalF I P (Function.update env x v) F =
          C * (evalF I P (Function.update env x (y v)) H * y')) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] :=
  antiderivSubstHoldsF_local hN fun env hc =>
    let ⟨C, y, h⟩ := h env hc
    ⟨fun _ => C, y, fun _ hF => ⟨.of_forall fun _ => rfl, hF.eventually_nhds.mono h⟩⟩

/-- `∫ F dx = κ (∫ H dy)[y = g]`, if `κ` has the value `C |x| / x` where `F` is defined. -/
theorem antiderivSubstHoldsF_sign {x N : String} {cs : List Cond} {F H g κe : Expr} (hN : N ≠ x)
    (h : ∀ env : String → ℝ, (∀ c ∈ cs, CondF Interp.real PowerExt.real env c) →
      ∃ (C : ℝ) (y : ℝ → ℝ), ∀ v : ℝ,
      (∀ᶠ w in 𝓝 v, DefinedF Interp.real PowerExt.real (Function.update env x w) F) → v ≠ 0 ∧
        (DefinedF Interp.real PowerExt.real (Function.update env x v) g ∧
          evalF Interp.real PowerExt.real (Function.update env x v) g = y v) ∧
        (∀ E, Off env E x N → E x = v → DefinedF Interp.real PowerExt.real E κe ∧
          evalF Interp.real PowerExt.real E κe = C * (|v| * v⁻¹)) ∧
        DefinedF Interp.real PowerExt.real (Function.update env x (y v)) H ∧
        ∃ y', HasStrictDerivAt y y' v ∧ y' ≠ 0 ∧
          evalF Interp.real PowerExt.real (Function.update env x v) F =
            C * (|v| * v⁻¹) *
              (evalF Interp.real PowerExt.real (Function.update env x (y v)) H * y')) :
    AntiderivSubstHoldsF Interp.real PowerExt.real x cs F (.app2 .mul κe (.var N)) [(N, H)]
      [(N, g)] :=
  antiderivSubstHoldsF_local hN fun env hc =>
    let ⟨C, y, h⟩ := h env hc
    ⟨fun v => C * (|v| * v⁻¹), y, fun t hF => ⟨by
      have h₀ := (h t hF).1
      rcases lt_or_gt_of_ne h₀ with h₁ | h₁
      · filter_upwards [Iio_mem_nhds h₁] with v (hv : v < 0)
        rw [abs_of_neg hv, abs_of_neg h₁, neg_mul, neg_mul, mul_inv_cancel₀ hv.ne,
          mul_inv_cancel₀ h₀]
      · filter_upwards [Ioi_mem_nhds h₁] with v (hv : 0 < v)
        rw [abs_of_pos hv, abs_of_pos h₁, mul_inv_cancel₀ hv.ne', mul_inv_cancel₀ h₀],
      hF.eventually_nhds.mono fun v hv => (h v hv).2⟩⟩

namespace RealRule

variable {A : String → ℝ} {e : Expr}

theorem def_inv : DefinedF Interp.real PowerExt.real A (.pow e (.int (-1))) ↔
    DefinedF Interp.real PowerExt.real A e ∧ evalF Interp.real PowerExt.real A e ≠ 0 := by
  constructor
  · rintro ⟨h, -, ⟨-, n, h₁, h₂⟩ | h₁⟩
    · refine ⟨h, h₂ ?_⟩
      have := (Interp.real.toInt?_eq _ _).1 h₁
      have : ((-1 : ℤ) : ℝ) = n := this
      rw [← Int.cast_injective this]; decide
    · exact ⟨h, PowerCalc.real.ne_zero _ _ h₁⟩
  · exact fun ⟨h, h₀⟩ => ⟨h, trivial, .inr (PowerCalc.real.int_defined _ _ h₀)⟩

theorem def_sq : DefinedF Interp.real PowerExt.real A (.pow e (.int 2)) ↔
    DefinedF Interp.real PowerExt.real A e :=
  ⟨fun h => h.1, fun h => ⟨h, trivial, .inl ⟨rfl, 2, (Interp.real.toInt?_eq _ _).2 rfl,
    fun h => absurd h (by decide)⟩⟩⟩

theorem def_root : DefinedF Interp.real PowerExt.real A (.app2 .root e (.int 2)) ↔
    DefinedF Interp.real PowerExt.real A e ∧ 0 ≤ evalF Interp.real PowerExt.real A e := by
  have : Interp.real.rootDefined (evalF Interp.real PowerExt.real A e) ((2 : ℤ) : ℝ) ↔ _ :=
    and_iff_right ((Interp.real.toInt?_eq _ 2).2 rfl)
  exact ⟨fun h => ⟨h.1, this.1 h.2.2⟩, fun h => ⟨h.1, trivial, this.2 h.2⟩⟩

theorem def_pow {p : Expr} (hp : p.closed = false) :
    DefinedF Interp.real PowerExt.real A (.pow e p) ↔ DefinedF Interp.real PowerExt.real A e ∧
      DefinedF Interp.real PowerExt.real A p ∧
        (0 < evalF Interp.real PowerExt.real A e ∨ evalF Interp.real PowerExt.real A e ≠ 0 ∧
          ∃ k : ℤ, evalF Interp.real PowerExt.real A p = k) := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.resolve_left fun h => ?_⟩, fun h => ⟨h.1, h.2.1, .inr h.2.2⟩⟩
  rw [hp] at h
  exact absurd h.1 (by decide)

theorem def_var (n : String) : DefinedF Interp.real PowerExt.real A (.var n) ↔ True := Iff.rfl

theorem def_int (k : ℤ) : DefinedF Interp.real PowerExt.real A (.int k) ↔ True := Iff.rfl

theorem def_bin (a b : Expr) :
    (DefinedF Interp.real PowerExt.real A (.app2 .add a b) ↔
      DefinedF Interp.real PowerExt.real A a ∧ DefinedF Interp.real PowerExt.real A b) ∧
    (DefinedF Interp.real PowerExt.real A (.app2 .mul a b) ↔
      DefinedF Interp.real PowerExt.real A a ∧ DefinedF Interp.real PowerExt.real A b) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem def_nat {k : ℤ} (hk : 0 ≤ k) (a : Expr) :
    DefinedF Interp.real PowerExt.real A (.pow a (.int k)) ↔ DefinedF Interp.real PowerExt.real A a :=
  ⟨fun h => h.1, fun h => ⟨h, trivial, .inl ⟨rfl, k, (Interp.real.toInt?_eq _ _).2 rfl,
    fun h => absurd h (by omega)⟩⟩⟩

theorem def_closed {p : Expr} (hp : ¬ ∃ k : ℤ, evalF Interp.real PowerExt.real A p = k)
    (hd : DefinedF Interp.real PowerExt.real A p) (a : Expr) :
    DefinedF Interp.real PowerExt.real A (.pow a p) ↔
      DefinedF Interp.real PowerExt.real A a ∧ 0 < evalF Interp.real PowerExt.real A a := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, hd, .inr (.inl h.2)⟩⟩
  rcases h.2.2 with ⟨-, n, h, -⟩ | h | ⟨-, h⟩
  · exact absurd ⟨n, (Interp.real.toInt?_eq _ _).1 h⟩ hp
  · exact h
  · exact absurd h hp

theorem quarter_not_int {k : ℤ} (hk : k = 1 ∨ k = 3) : ¬ ∃ j : ℤ, (k : ℝ) * 4⁻¹ = j := by
  rintro ⟨j, h⟩
  have : k = j * 4 := by
    have : (k : ℝ) = j * 4 := by rw [← h]; ring
    exact_mod_cast this
  omega

theorem def_quarter {k : ℤ} (hk : k = 1 ∨ k = 3) (a : Expr) :
    DefinedF Interp.real PowerExt.real A
        (.pow a (.app2 .mul (.int k) (.pow (.int 4) (.int (-1))))) ↔
      DefinedF Interp.real PowerExt.real A a ∧ 0 < evalF Interp.real PowerExt.real A a := by
  refine def_closed (p := .app2 .mul (.int k) (.pow (.int 4) (.int (-1)))) (fun ⟨j, h⟩ => quarter_not_int hk ⟨j, ?_⟩) 
    (show _ ∧ DefinedF _ _ A (.pow (.int 4) (.int (-1))) from
      ⟨trivial, def_inv.2 ⟨trivial, show ((4 : ℤ) : ℝ) ≠ 0 by norm_num⟩⟩) a
  rw [← h, ← Real.rpow_neg_one]
  simp [evalF, PowerExt.real]

/-- Where the functions of a rule are defined, for `simp only`. -/
theorem def_funs (a : Expr) :
    (DefinedF Interp.real PowerExt.real A (.app1 .exp a) ↔
      DefinedF Interp.real PowerExt.real A a) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .sin a) ↔
      DefinedF Interp.real PowerExt.real A a) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .cos a) ↔
      DefinedF Interp.real PowerExt.real A a) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .arctan a) ↔
      DefinedF Interp.real PowerExt.real A a) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .sinh a) ↔
      DefinedF Interp.real PowerExt.real A a) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .cosh a) ↔
      DefinedF Interp.real PowerExt.real A a) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .arcsinh a) ↔
      DefinedF Interp.real PowerExt.real A a) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .arccosh a) ↔
      DefinedF Interp.real PowerExt.real A a ∧ 1 ≤ evalF Interp.real PowerExt.real A a) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .arcsin a) ↔
      DefinedF Interp.real PowerExt.real A a ∧
        -1 ≤ evalF Interp.real PowerExt.real A a ∧ evalF Interp.real PowerExt.real A a ≤ 1) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .arccos a) ↔
      DefinedF Interp.real PowerExt.real A a ∧
        -1 ≤ evalF Interp.real PowerExt.real A a ∧ evalF Interp.real PowerExt.real A a ≤ 1) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .arctanh a) ↔
      DefinedF Interp.real PowerExt.real A a ∧
        -1 < evalF Interp.real PowerExt.real A a ∧ evalF Interp.real PowerExt.real A a < 1) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, and_iff_left trivial, and_iff_left trivial, and_iff_left trivial,
    and_iff_left trivial, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- `csc`, `sec`, `cot`, and `tan` over ℝ. -/
theorem def_ratios (a : Expr) :
    (DefinedF Interp.real PowerExt.real A (.app1 .csc a) ↔
      DefinedF Interp.real PowerExt.real A a ∧
        Real.sin (evalF Interp.real PowerExt.real A a) ≠ 0) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .cot a) ↔
      DefinedF Interp.real PowerExt.real A a ∧
        Real.sin (evalF Interp.real PowerExt.real A a) ≠ 0) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .sec a) ↔
      DefinedF Interp.real PowerExt.real A a ∧
        Real.cos (evalF Interp.real PowerExt.real A a) ≠ 0) ∧
    (DefinedF Interp.real PowerExt.real A (.app1 .tan a) ↔
      DefinedF Interp.real PowerExt.real A a ∧
        Real.cos (evalF Interp.real PowerExt.real A a) ≠ 0) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem eval_ratios (u : ℝ) :
    Interp.real.fn .csc u = (Real.sin u)⁻¹ ∧ Interp.real.fn .sec u = (Real.cos u)⁻¹ ∧
    Interp.real.fn .cot u = Real.cos u * (Real.sin u)⁻¹ ∧
    Interp.real.tan u = Real.sin u * (Real.cos u)⁻¹ :=
  ⟨one_div _, one_div _, Real.cot_eq_cos_div_sin u, Real.tan_eq_sin_div_cos u⟩

/-- The operations of a rule, for `simp only` after `evalF`. -/
theorem evals (u : ℝ) :
    Interp.real.root u 2 = √u ∧ u ^ (-1 : ℝ) = u⁻¹ ∧
    u ^ (2 : ℝ) = u ^ 2 ∧ Interp.real.exp u = Real.exp u ∧ Interp.real.sin u = Real.sin u ∧
    Interp.real.cos u = Real.cos u ∧ Interp.real.arctan u = Real.arctan u ∧
    Interp.real.fn .sinh u = Real.sinh u ∧ Interp.real.fn .cosh u = Real.cosh u ∧
    Interp.real.fn .arcsinh u = Real.arsinh u ∧ Interp.real.fn .arccosh u = Real.arcosh u ∧
    Interp.real.fn .arcsin u = Real.arcsin u ∧ Interp.real.fn .arccos u = Real.arccos u ∧
    Interp.real.fn .arctanh u = Real.artanh u :=
  ⟨rfl, Real.rpow_neg_one u, Real.rpow_two u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

theorem pow_eq (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl

/-- Integer literals. -/
theorem casts : ((1 : ℤ) : ℝ) = 1 ∧ ((-1 : ℤ) : ℝ) = -1 ∧ ((2 : ℤ) : ℝ) = 2 ∧
    ((3 : ℤ) : ℝ) = 3 ∧ ((4 : ℤ) : ℝ) = 4 := by norm_num

/-- `exp (n artanh w) = ((1 + w) / (1 - w)) ^ (n / 2)`. -/
theorem exp_artanh {w : ℝ} (h₁ : -1 < w) (h₂ : w < 1) (n : ℝ) :
    Real.exp (n * Real.artanh w) = (1 + w) ^ (n * 2⁻¹) * ((1 - w) ^ (n * 2⁻¹))⁻¹ := by
  have a : 0 < 1 + w := by linarith
  have b : 0 < 1 - w := by linarith
  rw [Real.artanh_eq_half_log ⟨h₁.le, h₂.le⟩, Real.log_div a.ne' b.ne', Real.rpow_def_of_pos a,
    Real.rpow_def_of_pos b, ← Real.exp_neg, ← Real.exp_add]
  congr 1; ring

theorem inv_rpow_add_two {v : ℝ} (hv : 0 < v) (m : ℝ) :
    v⁻¹ ^ (m + 2) = (v ^ m)⁻¹ * (v ^ 2)⁻¹ := by
  rw [Real.inv_rpow hv.le, Real.rpow_add hv, mul_inv, Real.rpow_two]

theorem rpow_mul_inv_rpow {v : ℝ} (hv : 0 < v) (m : ℝ) : v ^ m * v⁻¹ ^ m = 1 := by
  rw [Real.inv_rpow hv.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hv m).ne']

theorem not_int {e : Expr} (h : CondF Interp.real PowerExt.real A (.nint e)) :
    ¬ ∃ k : ℤ, evalF Interp.real PowerExt.real A e = k :=
  fun ⟨k, hk⟩ => h.2 ⟨k, (Interp.real.toInt?_eq _ _).2 hk⟩

theorem int {e : Expr} (h : CondF Interp.real PowerExt.real A (.int e)) :
    ∃ k : ℤ, evalF Interp.real PowerExt.real A e = k :=
  let ⟨k, hk⟩ := h.2; ⟨k, (Interp.real.toInt?_eq _ _).1 hk⟩

/-- `(c u) ^ p = c ^ p u ^ p`, if `u > 0`, and `p` is an integer or `c > 0`. -/
theorem mul_base {c u p : ℝ} (h : (∃ k : ℤ, p = k) ∨ 0 < c) (hu : 0 < u) :
    (c * u) ^ p = c ^ p * u ^ p := by
  rcases h with ⟨k, rfl⟩ | h
  · simp only [Real.rpow_intCast, mul_zpow]
  · exact Real.mul_rpow h.le hu.le

theorem defined_of {c p : ℝ} (h : (∃ k : ℤ, p = k) ∨ 0 < c) (hc : c ≠ 0) :
    0 < c ∨ c ≠ 0 ∧ ∃ k : ℤ, p = k := h.symm.imp_right fun h => ⟨hc, h⟩

theorem rpow_ne {c p : ℝ} (h : (∃ k : ℤ, p = k) ∨ 0 < c) (hc : c ≠ 0) : c ^ p ≠ 0 :=
  PowerAlg.real.ne_zero _ _ (defined_of h hc)

/-- A power with an exponent that is not an integer has a positive base. -/
theorem pos_of_not_int {u p : ℝ} (h : ¬ ∃ k : ℤ, p = k) (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    0 < u := hu.resolve_right fun h' => h h'.2

theorem mul_int {c u p : ℝ} (h : ∃ k : ℤ, p = k) : (c * u) ^ p = c ^ p * u ^ p := by
  obtain ⟨k, rfl⟩ := h
  simp only [Real.rpow_intCast, mul_zpow]

theorem mul_rpow {u v p : ℝ} (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k)
    (hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (0 < u * v ∨ u * v ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (u * v) ^ p = u ^ p * v ^ p := by
  have hu₀ : u ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hv₀ : v ≠ 0 := hv.elim (fun h => h.ne') fun h => h.1
  by_cases h : ∃ k : ℤ, p = k
  · exact ⟨.inr ⟨mul_ne_zero hu₀ hv₀, h⟩, mul_int h⟩
  · have h₁ := hu.resolve_right fun h' => h h'.2
    have h₂ := hv.resolve_right fun h' => h h'.2
    exact ⟨.inl (mul_pos h₁ h₂), Real.mul_rpow h₁.le h₂.le⟩

theorem sqrt_rpow {u : ℝ} (hu : 0 < u) (p : ℝ) : √u ^ (2 * p + 1) = u ^ p * √u := by
  rw [Real.rpow_add (Real.sqrt_pos.2 hu), Real.rpow_one, Real.rpow_mul (Real.sqrt_nonneg u),
    Real.rpow_two, Real.sq_sqrt hu.le]

theorem below {c r v : ℝ} (hc : c ≠ 0) (h : ∀ᶠ w in 𝓝 v, c * w ≤ r) : c * v < r := by
  have h₁ : ∀ᶠ z in 𝓝 (c * v), z ≤ r := by
    rw [← show (𝓝 v).map (c * ·) = 𝓝 (c * v) from (Homeomorph.mulLeft₀ c hc).map_nhds_eq v]
    exact h
  have h₂ : c * v ∈ interior (Set.Iic r) := mem_interior_iff_mem_nhds.2 h₁
  rwa [interior_Iic] at h₂

theorem above {c r v : ℝ} (hc : c ≠ 0) (h : ∀ᶠ w in 𝓝 v, r ≤ c * w) : r < c * v := by
  have h₁ : ∀ᶠ z in 𝓝 (c * v), r ≤ z := by
    rw [← show (𝓝 v).map (c * ·) = 𝓝 (c * v) from (Homeomorph.mulLeft₀ c hc).map_nhds_eq v]
    exact h
  have h₂ : c * v ∈ interior (Set.Ici r) := mem_interior_iff_mem_nhds.2 h₁
  rwa [interior_Ici] at h₂

theorem half_not_int {p : ℝ} (h : ∃ k : ℤ, p + 2⁻¹ = k) : ¬ ∃ k : ℤ, p = k := by
  rintro ⟨j, rfl⟩
  obtain ⟨k, h⟩ := h
  have : 2 * j + 1 = 2 * k := by
    have : 2 * (j : ℝ) + 1 = 2 * k := by rw [← h]; ring
    exact_mod_cast this
  omega

/-- `x ^ (2 (p + 1)) = (x²) ^ p x |x|`, if `2 (p + 1)` is an integer and `p` is not. -/
theorem rpow_odd {x p : ℝ} (hx : x ≠ 0) (h : ∃ k : ℤ, 2 * (p + 1) = k) (hp : ¬ ∃ k : ℤ, p = k) :
    x ^ (2 * (p + 1)) = (x ^ 2) ^ p * (x * |x|) := by
  obtain ⟨k, h⟩ := h
  have hk : Odd k := by
    by_contra hk
    obtain ⟨j, rfl⟩ := Int.not_odd_iff_even.1 hk
    exact hp ⟨j - 1, by push_cast at h ⊢; linarith⟩
  have hx' := abs_pos.2 hx
  have e : |x| ^ (2 * (p + 1)) = (x ^ 2) ^ p * |x| ^ 2 := by
    rw [mul_add, Real.rpow_add hx', Real.rpow_mul hx'.le, Real.rpow_two, sq_abs, mul_one,
      Real.rpow_two, sq_abs]
  rcases lt_or_gt_of_ne hx with h₀ | h₀
  · have : x ^ (2 * (p + 1)) = -|x| ^ (2 * (p + 1)) := by
      rw [h, Real.rpow_intCast, Real.rpow_intCast, abs_of_neg h₀, hk.neg_zpow, neg_neg]
    rw [this, e, abs_of_neg h₀]
    ring
  · rw [abs_of_pos h₀] at e ⊢
    rw [e]
    ring

theorem rpow_quarter {u : ℝ} (hu : 0 < u) : (u ^ (4⁻¹ : ℝ)) ^ (4 : ℝ) = u := by
  rw [← Real.rpow_mul hu.le]; norm_num

theorem hasStrictDerivAt_quarter {f : ℝ → ℝ} {f' v : ℝ} (hf : HasStrictDerivAt f f' v)
    (hv : 0 < f v) :
    HasStrictDerivAt (fun w => f w ^ (4⁻¹ : ℝ)) (f' * (f v ^ (4⁻¹ : ℝ) * (4 * f v)⁻¹)) v := by
  refine ((Real.hasStrictDerivAt_rpow_const_of_ne hv.ne' _).comp v hf).congr_deriv ?_
  rw [Real.rpow_sub_one hv.ne', mul_inv]
  ring

theorem hasStrictDerivAt_inv {v : ℝ} (hv : v ≠ 0) :
    HasStrictDerivAt (fun w : ℝ => w⁻¹) (-(v ^ 2)⁻¹) v :=
  _root_.hasStrictDerivAt_inv hv

end RealRule

end OSR.FractionalPower
