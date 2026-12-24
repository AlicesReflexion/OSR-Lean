module

public import OSR.Rubi.C6.S6_1_12.Proofs1
public import OSR.Rubi.C6.S6_1_12.Proofs2
public import OSR.Rubi.C6.S6_1_12.Proofs5
public import OSR.Rubi.C6.S6_1_12.Proofs10
public import OSR.Rubi.C6.S6_1_12.Stated6
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.TanCarry

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: substitutions `x → 1/x` and `x → (e x)^(-1/k)`, integration by parts,
and `cosh(d x^n)/x` over ℂ

The rules come in pairs for `sinh` and `cosh`; most lemmas are for any function `f`. -/

namespace OSR.Rubi.S6_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-! ## Powers of `e x` -/

variable (I P) in
/-- A positive factor of the base changes nothing about where a power is defined. -/
def PosMul : Prop := ∀ e u p : 𝕜, I.lt 0 e → P.powDefined u p → P.powDefined (e * u) p

theorem PosMul.real (E : Ext ℝ) : PosMul (Interp.real.withExt E) (PowerExt.realWith E) := by
  rintro e u p (he : 0 < e) (h | ⟨h, k, rfl⟩)
  · exact .inl (mul_pos he h)
  · exact .inr ⟨mul_ne_zero he.ne' h, k, rfl⟩

theorem PosMul.complex (E : Ext ℂ) : PosMul (Interp.complex.withExt E) (PowerExt.complexWith E) := by
  rintro e u p he h
  obtain ⟨-, him, hre⟩ : (0 : ℂ).im = 0 ∧ e.im = 0 ∧ (0 : ℂ).re < e.re := he
  have hr : e = (e.re : ℂ) := Complex.ext rfl (by simpa using him)
  have h0 : 0 < e.re := by simpa using hre
  rcases h with h | ⟨h, k, rfl⟩
  · refine .inl ?_
    rw [hr]
    rw [Complex.mem_slitPlane_iff] at h ⊢
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact h.imp (mul_pos h0) (mul_ne_zero h0.ne')
  · refine .inr ⟨mul_ne_zero (fun h => ?_) h, k, rfl⟩
    rw [h] at h0
    simp at h0

theorem PosMul.real' : PosMul Interp.real PowerExt.real := PosMul.real Interp.real.ext

theorem PosMul.complex' : PosMul Interp.complex PowerExt.complex := PosMul.complex Interp.complex.ext

/-- `(e v)^n = e^n v^n` for an integer `n` or a positive `e`. -/
theorem scaled_pow (K : PowerCalc I P) (A : PowerAlg I P) (T : PosMul I P) {e v n : 𝕜}
    (h : (∃ k : ℤ, n = k) ∨ I.lt 0 e) (he : e ≠ 0) (hv : P.powDefined v n) :
    P.powDefined (e * v) n ∧ P.powDefined e n ∧ P.pow (e * v) n = P.pow e n * P.pow v n := by
  have h1 : P.powDefined (e * v) n := h.elim
    (fun ⟨k, hk⟩ => hk ▸ K.int_defined _ _ (mul_ne_zero he (K.ne_zero _ _ hv))) (T _ _ _ · hv)
  exact ⟨h1, A.mul_base e v n h h1 hv⟩

/-! ## The substitution `x → 1/x`, #5 #6 #49 #50 -/

theorem rule5_source_substF (K : PowerCalc I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule5_source.x rule5_source.conditions rule5_source.body
      rule5_source.result rule5_source.integrals rule5_source.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_occurs "n" (by decide) hd
    ⟨hv, .inv_two K hv (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
      (.app2 _ (.var rfl) (.inv_pow R)))))) (.var rfl) (by decide))⟩

theorem rule5_source_fractional_complex : rule5_source.HoldsF .complex :=
  rule5_source_substF PowerCalc.complex PowerReciprocal.complex

theorem rule6_source_substF (K : PowerCalc I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule6_source.x rule6_source.conditions rule6_source.body
      rule6_source.result rule6_source.integrals rule6_source.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_occurs "n" (by decide) hd
    ⟨hv, .inv_two K hv (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
      (.app2 _ (.var rfl) (.inv_pow R)))))) (.var rfl) (by decide))⟩

theorem rule6_source_fractional_complex : rule6_source.HoldsF .complex :=
  rule6_source_substF PowerCalc.complex PowerReciprocal.complex

theorem rule49_source_substF (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule49_source.x rule49_source.conditions rule49_source.body
      rule49_source.result rule49_source.integrals rule49_source.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_occurs "n" (by decide) hd
    ⟨hv, .swap' (.inv_pow K A R hv) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
      (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R)))))) (.var rfl) (by decide))⟩

theorem rule49_source_fractional_complex : rule49_source.HoldsF .complex :=
  rule49_source_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

theorem rule50_source_substF (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule50_source.x rule50_source.conditions rule50_source.body
      rule50_source.result rule50_source.integrals rule50_source.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_occurs "n" (by decide) hd
    ⟨hv, .swap' (.inv_pow K A R hv) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
      (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R)))))) (.var rfl) (by decide))⟩

theorem rule50_source_fractional_complex : rule50_source.HoldsF .complex :=
  rule50_source_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

/-! ## Integration by parts, #27 #28 -/

/-- The derivative of `e^(n-1) (e v)^(m-n+1) g(c + d v^n) / (d n)` less its second part. -/
theorem parts_deriv (K : PowerCalc I P) (A : PowerAlg I P) (T : PosMul I P) {g g' : 𝕜 → 𝕜}
    (hg : ∀ u, HasDerivAt g (g' u) u) {c d e m n t : 𝕜} {Φ : 𝕜 → 𝕜}
    (h : (∃ k : ℤ, n = k) ∨ I.lt 0 e) (hd : d ≠ 0) (hn : n ≠ 0)
    (h1 : P.powDefined (e * t) m) (h2 : P.powDefined t n)
    (hΦ : HasDerivAt Φ (P.pow (e * t) (m + -n) * g (c + d * P.pow t n)) t) :
    HasDerivAt (fun v => P.pow e (n + -1) * P.pow (e * v) (m + -n + 1) * g (c + d * P.pow v n) *
        (d * n)⁻¹ + -P.pow e n * (m + -n + 1) * (d * n)⁻¹ * Φ v)
      (P.pow (e * t) m * g' (c + d * P.pow t n)) t := by
  have het := K.ne_zero _ _ h1
  have he : e ≠ 0 := left_ne_zero_of_mul het
  have ht := K.ne_zero _ _ h2
  obtain ⟨h3, h4, e3⟩ := scaled_pow K A T h he h2
  obtain ⟨h5, e5⟩ := A.mul_int _ _ (-1) h3
  rw [show n * ((-1 : ℤ) : 𝕜) = -n by push_cast; ring] at h5
  obtain ⟨h6, -⟩ := A.add _ _ _ h1 h5
  have h7 := K.defined_of_eq 1 h6 (q := m + -n + 1) (by push_cast; ring)
  have em : P.pow (e * t) m = P.pow (e * t) (m + -n) * (P.pow e n * P.pow t n) := by
    rw [← e3, ← (A.add _ _ _ h6 h3).2]
    congr 1
    ring
  have H := ((((K.hasDerivAt_scale h7).const_mul (P.pow e (n + -1))).fun_mul ((hg _).comp t
    (((K.hasDerivAt_var h2).const_mul d).const_add c))).mul_const (d * n)⁻¹).fun_add
      (hΦ.const_mul (-P.pow e n * (m + -n + 1) * (d * n)⁻¹))
  refine H.congr_deriv ?_
  rw [em, K.pow_eq 1 het (p := m + -n) (q := m + -n + 1) (by push_cast; ring),
    K.pow_eq (-1) he (p := n) (q := n + -1) (by push_cast; ring)]
  simp only [Function.comp_apply, zpow_one, zpow_neg_one]
  generalize P.pow (e * t) (m + -n) = X
  generalize P.pow t n = Y
  generalize P.pow e n = Z
  generalize g (c + d * Y) = G
  generalize g' (c + d * Y) = G'
  field_simp
  ring

/-- Where the integrand is defined, so are the parts. -/
theorem parts_defined (K : PowerCalc I P) (A : PowerAlg I P) (T : PosMul I P) {e m n t : 𝕜}
    (h : (∃ k : ℤ, n = k) ∨ I.lt 0 e) (h1 : P.powDefined (e * t) m) (h2 : P.powDefined t n) :
    P.powDefined (e * t) (m + -n) ∧ P.powDefined (e * t) (m + -n + 1) ∧
      P.powDefined e (n + -1) ∧ P.powDefined e n := by
  have he : e ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h1)
  obtain ⟨h3, h4, -⟩ := scaled_pow K A T h he h2
  have h5 := (A.mul_int _ _ (-1) h3).1
  rw [show n * ((-1 : ℤ) : 𝕜) = -n by push_cast; ring] at h5
  have h6 := (A.add _ _ _ h1 h5).1
  exact ⟨h6, K.defined_of_eq 1 h6 (by push_cast; ring), K.defined_of_eq (-1) h4 (by push_cast; ring),
    h4⟩

theorem rule27_recF (K : PowerCalc I P) (A : PowerAlg I P) (T : PosMul I P) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv, I.toInt?_eq, fc.sinh_def, fc.cosh_def] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨hn, hd, hn0⟩ := hcs
  have hP := hF.1.and hF.2 |>.mono fun v hv => parts_defined K A T hn hv.1 hv.2
  refine ⟨⟨hP.mono fun _ h => h.1, hF.2⟩, fun Φ hΦ => ⟨⟨⟨⟨⟨hP.self_of_nhds.2.2.1,
    hP.mono fun _ h => h.2.1⟩, hF.2⟩, .inl ⟨hd, hn0⟩⟩, hP.self_of_nhds.2.2.2, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  refine ((parts_deriv K A T fc.cosh hn hd hn0 hF.1.self_of_nhds hF.2.self_of_nhds
    hΦ).congr_of_eventuallyEq (.of_forall fun v => ?_))
  simp only [K.pow_neg_one]
  ring

theorem rule27_fractional_real : rule27.HoldsF .real :=
  rule27_recF PowerCalc.real PowerAlg.real PosMul.real' FunCalc.real

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  rule27_recF PowerCalc.complex PowerAlg.complex PosMul.complex' FunCalc.complex

theorem rule28_recF (K : PowerCalc I P) (A : PowerAlg I P) (T : PosMul I P) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv, I.toInt?_eq, fc.sinh_def, fc.cosh_def] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨hn, hd, hn0⟩ := hcs
  have hP := hF.1.and hF.2 |>.mono fun v hv => parts_defined K A T hn hv.1 hv.2
  refine ⟨⟨hP.mono fun _ h => h.1, hF.2⟩, fun Φ hΦ => ⟨⟨⟨⟨⟨hP.self_of_nhds.2.2.1,
    hP.mono fun _ h => h.2.1⟩, hF.2⟩, .inl ⟨hd, hn0⟩⟩, hP.self_of_nhds.2.2.2, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  refine ((parts_deriv K A T fc.sinh hn hd hn0 hF.1.self_of_nhds hF.2.self_of_nhds
    hΦ).congr_of_eventuallyEq (.of_forall fun v => ?_))
  simp only [K.pow_neg_one]
  ring

theorem rule28_fractional_real : rule28.HoldsF .real :=
  rule28_recF PowerCalc.real PowerAlg.real PosMul.real' FunCalc.real

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  rule28_recF PowerCalc.complex PowerAlg.complex PosMul.complex' FunCalc.complex

/-! ## `x^(n-1) sinh(a + b x^n)^p cosh(a + b x^n)`, #73 #74 -/

theorem power_rule (K : PowerCalc I P) {g g' : 𝕜 → 𝕜} (hg : ∀ u, HasDerivAt g (g' u) u)
    {a b n p t : 𝕜} (hp : p + 1 ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0) (h1 : P.powDefined t n)
    (h2 : P.powDefined (g (a + b * P.pow t n)) p) :
    HasDerivAt (fun v => P.pow (g (a + b * P.pow v n)) (p + 1) * (b * n * (p + 1))⁻¹)
      (P.pow t (n + -1) * P.pow (g (a + b * P.pow t n)) p * g' (a + b * P.pow t n)) t := by
  have h3 := K.defined_of_eq 1 h2 (q := p + 1) (by push_cast; ring)
  refine ((K.hasDerivAt_comp' (f := fun v => g (a + b * P.pow v n)) h3 ((hg _).comp t
    (((K.hasDerivAt_var h1).const_mul b).const_add a))).mul_const _).congr_deriv ?_
  have ht := K.ne_zero _ _ h1
  have h0 := K.ne_zero _ _ h2
  rw [K.pow_eq 1 h0 (p := p) (q := p + 1) (by push_cast; ring),
    K.pow_eq (-1) ht (p := n) (q := n + -1) (by push_cast; ring)]
  simp only [zpow_one, zpow_neg_one]
  field_simp

theorem rule73_holdsF (K : PowerCalc I P) (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule73.conditions rule73.body rule73.result := by
  intro env hcs t hF
  simp [rule73, CondF, DefinedF, evalF, K.pow_neg_one, fc.sinh_def, fc.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hp, hb, hn⟩ := hcs
  have hp' : p + 1 ≠ 0 := fun h => hp (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨⟨hF.1.2.1, hF.1.2.2.mono fun v hv => K.defined_of_eq 1 hv (by push_cast; ring)⟩,
    .inl ⟨⟨hb, hn⟩, hp'⟩⟩, ?_⟩
  refine ((power_rule K fc.sinh hp' hb hn hF.2.self_of_nhds
    hF.1.2.2.self_of_nhds).congr_of_eventuallyEq (.of_forall fun v => ?_))
  simp

theorem rule73_fractional_real : rule73.HoldsF .real := rule73_holdsF PowerCalc.real FunCalc.real

theorem rule73_fractional_complex : rule73.HoldsF .complex :=
  rule73_holdsF PowerCalc.complex FunCalc.complex

theorem rule74_holdsF (K : PowerCalc I P) (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule74.conditions rule74.body rule74.result := by
  intro env hcs t hF
  simp [rule74, CondF, DefinedF, evalF, K.pow_neg_one, fc.sinh_def, fc.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hp, hb, hn⟩ := hcs
  have hp' : p + 1 ≠ 0 := fun h => hp (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨⟨hF.1.2.1, hF.1.2.2.mono fun v hv => K.defined_of_eq 1 hv (by push_cast; ring)⟩,
    .inl ⟨⟨hb, hn⟩, hp'⟩⟩, ?_⟩
  refine ((power_rule K fc.cosh hp' hb hn hF.2.self_of_nhds
    hF.1.2.2.self_of_nhds).congr_of_eventuallyEq (.of_forall fun v => ?_))
  simp

theorem rule74_fractional_real : rule74.HoldsF .real := rule74_holdsF PowerCalc.real FunCalc.real

theorem rule74_fractional_complex : rule74.HoldsF .complex :=
  rule74_holdsF PowerCalc.complex FunCalc.complex

/-! ## The substitution `x → (e x)^(-1/k)`, #51 #52 -/

/-- What the substitution `y = (e v)^(-1/k)`, `k` the denominator of `q`, does to the integrand. -/
theorem inverse_root (K : PowerCalc I P) (A : PowerAlg I P) (T : PosMul I P) (R : PowerReciprocal P)
    (L : PowerRoot P) {e n v : 𝕜} {q : ℚ} (h : (∃ k : ℤ, n = k) ∨ I.lt 0 e)
    (h1 : P.powDefined (e * v) q) (h2 : P.powDefined v n) :
    P.powDefined (e * v) (q.den : 𝕜)⁻¹ ∧ P.powDefined e n ∧
      P.powDefined (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹ (q.den * n) ∧
      (P.pow (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹ (q.den * n))⁻¹ * (P.pow e n)⁻¹ = P.pow v n ∧
      P.powDefined (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹ (q.den * (q + 1) + 1) ∧
      P.pow (e * v) q = -(q.den * e⁻¹) *
        ((P.pow (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹ (q.den * (q + 1) + 1))⁻¹ *
          (-((P.pow (e * v) (q.den : 𝕜)⁻¹) ^ 2)⁻¹ *
            ((q.den : 𝕜)⁻¹ * P.pow (e * v) ((q.den : 𝕜)⁻¹ - 1) * e))) := by
  have hev := K.ne_zero _ _ h1
  have he : e ≠ 0 := left_ne_zero_of_mul hev
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hr := A.root_defined K h1
  have hy := A.ne_zero _ _ hr
  obtain ⟨h3, h4, e3⟩ := scaled_pow K A T h he h2
  obtain ⟨h5, e5⟩ := L _ n q.den q.den_ne_zero hr h3
  obtain ⟨h6, e6⟩ := A.mul_int _ _ (-1) h5
  obtain ⟨h7, e7⟩ := R _ _ h6
  have en : -((q.den : 𝕜) * n * ((-1 : ℤ) : 𝕜)) = q.den * n := by push_cast; ring
  rw [en] at h7 e7
  have hN : (q.den : 𝕜) * (q + 1) + 1 = ((q.num + q.den + 1 : ℤ) : 𝕜) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  have hb : P.pow (e * v) (q.den : 𝕜)⁻¹ ^ q.den = e * v := by
    have := (A.mul_int _ _ q.den hr).2
    rw [zpow_natCast] at this
    rw [← this, Int.cast_natCast, inv_mul_cancel₀ hk, K.pow_one]
  have eq : P.pow (e * v) q = P.pow (e * v) (q.den : 𝕜)⁻¹ ^ q.num := by
    rw [← (A.mul_int _ _ q.num hr).2, Rat.cast_def]
    congr 1
    field_simp
  refine ⟨hr, h4, h7, ?_, hN ▸ K.int_defined _ _ (inv_ne_zero hy), ?_⟩
  · rw [e7, e6, e5, e3, zpow_neg_one, inv_inv, mul_comm (P.pow e n)]
    exact mul_inv_cancel_right₀ (A.ne_zero _ _ h4) _
  · rw [hN, K.pow_int, eq, K.pow_eq (-1) hev (p := (q.den : 𝕜)⁻¹) (q := (q.den : 𝕜)⁻¹ - 1)
      (by push_cast; ring), zpow_neg_one]
    generalize P.pow (e * v) (q.den : 𝕜)⁻¹ = y at *
    rw [← hb, inv_zpow, inv_inv, zpow_add₀ hy, zpow_add₀ hy, zpow_natCast, zpow_one]
    field_simp

theorem rule51_substF (K : PowerCalc I P) (A : PowerAlg I P) (T : PosMul I P)
    (R : PowerReciprocal P) (L : PowerRoot P) (D : ReadsDenominator I) (fc : FunCalc I) :
    AntiderivSubstHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals
      rule51.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ?_
  simp [rule51, CondF, DefinedF, evalF, I.toInt?_eq, fc.sinh_def] at hcs hF
  obtain ⟨hn, q, hq⟩ := hcs
  obtain ⟨hD, eD⟩ := D.eval (P := P) (A := env) (m := "m") hq
  simp only [DefinedF, DefinedArgsF, evalF, evalArgsF, true_and] at hD eD
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  simp [rule51, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one,
    fc.sinh_def, hD, eD, hk]
  rw [hq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  have H := (hF.1.and hF.2.1).mono fun v hv => inverse_root K A T R L hn hv.1 hv.2
  obtain ⟨h1, h2, h3, e3, h4, e4⟩ := H.self_of_nhds
  have he : e ≠ 0 := K.ne_zero _ _ h2
  have hy : ∀ᶠ v in 𝓝 t, P.pow (e * v) (q.den : 𝕜)⁻¹ ≠ 0 := H.mono fun v h => A.ne_zero _ _ h.1
  have hs : HasStrictDerivAt (fun v => (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹)
      (-((P.pow (e * t) (q.den : 𝕜)⁻¹) ^ 2)⁻¹ *
        ((q.den : 𝕜)⁻¹ * P.pow (e * t) ((q.den : 𝕜)⁻¹ - 1) * e)) t := by
    have hl : HasStrictDerivAt (fun v => e * v) e t := by
      simpa using (hasStrictDerivAt_id t).const_mul e
    exact (hasStrictDerivAt_inv hy.self_of_nhds).comp t ((K.hasStrictDerivAt h1).comp t hl)
  refine ⟨⟨H.mono fun v h => h.1, hy.mono fun v h => .inl h⟩, -(q.den * e⁻¹), _, hs, ?_, ⟨⟨⟨⟨h2, H.mono fun v h => h.2.2.1⟩,
        H.mono fun v h => .inl ⟨A.ne_zero _ _ h2, A.ne_zero _ _ h.2.2.1⟩⟩, ?_⟩,
        H.mono fun v h => h.2.2.2.2.1, H.mono fun v h => .inl (A.ne_zero _ _ h.2.2.2.2.1)⟩,
    ?_, fun Φ v => ⟨.inl he, by ring⟩⟩
  · have h5 : P.pow (e * t) ((q.den : 𝕜)⁻¹ - 1) ≠ 0 :=
      A.ne_zero _ _ (K.defined_of_eq (-1) h1 (by push_cast; ring))
    exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hy.self_of_nhds)))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hk) h5) he)
  · filter_upwards [H, hF.2.2] with v h h'
    rwa [h.2.2.2.1]
  · rw [e3, e4]
    ring

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads, Heads.denominator], fun E hE => rule51_substF
    (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E) (.real E) (.realWith E) (.realWith E)
    (hE Heads.denominator (by simp [rule51.heads]) _ rfl) (.realWith E)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨by simp [Supported, rule51.heads, Heads.denominator], fun E hE => rule51_substF
    (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E) (.complex E) (.complexWith E)
    (.complexWith E) (hE Heads.denominator (by simp [rule51.heads]) _ rfl) (.complexWith E)⟩

theorem rule52_substF (K : PowerCalc I P) (A : PowerAlg I P) (T : PosMul I P)
    (R : PowerReciprocal P) (L : PowerRoot P) (D : ReadsDenominator I) (fc : FunCalc I) :
    AntiderivSubstHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals
      rule52.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ?_
  simp [rule52, CondF, DefinedF, evalF, I.toInt?_eq, fc.cosh_def] at hcs hF
  obtain ⟨hn, q, hq⟩ := hcs
  obtain ⟨hD, eD⟩ := D.eval (P := P) (A := env) (m := "m") hq
  simp only [DefinedF, DefinedArgsF, evalF, evalArgsF, true_and] at hD eD
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  simp [rule52, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one,
    fc.cosh_def, hD, eD, hk]
  rw [hq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  have H := (hF.1.and hF.2.1).mono fun v hv => inverse_root K A T R L hn hv.1 hv.2
  obtain ⟨h1, h2, h3, e3, h4, e4⟩ := H.self_of_nhds
  have he : e ≠ 0 := K.ne_zero _ _ h2
  have hy : ∀ᶠ v in 𝓝 t, P.pow (e * v) (q.den : 𝕜)⁻¹ ≠ 0 := H.mono fun v h => A.ne_zero _ _ h.1
  have hs : HasStrictDerivAt (fun v => (P.pow (e * v) (q.den : 𝕜)⁻¹)⁻¹)
      (-((P.pow (e * t) (q.den : 𝕜)⁻¹) ^ 2)⁻¹ *
        ((q.den : 𝕜)⁻¹ * P.pow (e * t) ((q.den : 𝕜)⁻¹ - 1) * e)) t := by
    have hl : HasStrictDerivAt (fun v => e * v) e t := by
      simpa using (hasStrictDerivAt_id t).const_mul e
    exact (hasStrictDerivAt_inv hy.self_of_nhds).comp t ((K.hasStrictDerivAt h1).comp t hl)
  refine ⟨⟨H.mono fun v h => h.1, hy.mono fun v h => .inl h⟩, -(q.den * e⁻¹), _, hs, ?_, ⟨⟨⟨⟨h2, H.mono fun v h => h.2.2.1⟩,
        H.mono fun v h => .inl ⟨A.ne_zero _ _ h2, A.ne_zero _ _ h.2.2.1⟩⟩, ?_⟩,
        H.mono fun v h => h.2.2.2.2.1, H.mono fun v h => .inl (A.ne_zero _ _ h.2.2.2.2.1)⟩,
    ?_, fun Φ v => ⟨.inl he, by ring⟩⟩
  · have h5 : P.pow (e * t) ((q.den : 𝕜)⁻¹ - 1) ≠ 0 :=
      A.ne_zero _ _ (K.defined_of_eq (-1) h1 (by push_cast; ring))
    exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hy.self_of_nhds)))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hk) h5) he)
  · filter_upwards [H, hF.2.2] with v h h'
    rwa [h.2.2.2.1]
  · rw [e3, e4]
    ring

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads, Heads.denominator], fun E hE => rule52_substF
    (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E) (.real E) (.realWith E) (.realWith E)
    (hE Heads.denominator (by simp [rule52.heads]) _ rfl) (.realWith E)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads, Heads.denominator], fun E hE => rule52_substF
    (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E) (.complex E) (.complexWith E)
    (.complexWith E) (hE Heads.denominator (by simp [rule52.heads]) _ rfl) (.complexWith E)⟩

/-! ## The substitution `x → 1/x` with the locally constant factor `(e x)^m (1/x)^m`, #53 #54 -/

/-- `(e v)^m (1/v)^m` is locally constant. -/
theorem inverse_factor_deriv (K : PowerCalc I P) {e m v : 𝕜} (h1 : P.powDefined (e * v) m)
    (h2 : P.powDefined v⁻¹ m) :
    HasDerivAt (fun v => -P.pow (e * v) m * P.pow v⁻¹ m) 0 v := by
  have hev := K.ne_zero _ _ h1
  have he : e ≠ 0 := left_ne_zero_of_mul hev
  have hv : v ≠ 0 := right_ne_zero_of_mul hev
  refine ((K.hasDerivAt_scale h1).fun_neg.fun_mul (K.hasDerivAt_comp' (f := fun v => v⁻¹) h2
    (hasDerivAt_inv hv))).congr_deriv ?_
  field_simp
  ring

/-- Off the cut of `(1/x)^m`, that is where `x` is not a negative real number. -/
theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex := by
  refine ⟨by simp [Supported, rule53.heads], fun E _ => ⟨cutThin_of_moves (by decide), ?_⟩⟩
  have K := PowerCalc.complexWith E
  have A := Toolkit.PowerAlg.complexWith E
  have R := PowerReciprocal.complexWith E
  have fc := FunCalc.complexWith E
  simp only [CRule.HoldsShapeF, CRule.offCut, rule53, CRule.HoldsShapeOfF]
  refine antiderivSubstHoldsF_deriv (by decide) fun env _ =>
    ⟨fun v => -(PowerExt.complexWith E).pow (env "e" * v) (env "m") * (PowerExt.complexWith E).pow v⁻¹ (env "m"),
      fun v => v⁻¹, fun v hd => ?_⟩
  obtain ⟨hF, hc⟩ := (definedF_cutAway_complex _ _).1 hd
  have hs : v ∈ Complex.slitPlane := by simpa [DefinedF, evalF] using hc
  have hv := Complex.slitPlane_ne_zero hs
  have hi : ∀ p, (PowerExt.complexWith E).powDefined v⁻¹ p := fun p =>
    .inl (reciprocal_mem_slitPlane hs)
  rw [evalF_cutAway]
  simp [DefinedF, evalF, fc.sinh_def] at hF
  have hm := K.pow_eq 2 (inv_ne_zero hv) (p := env "m") (q := env "m" + 2) (by push_cast; ring)
  have hn : (PowerExt.complexWith E).pow v⁻¹ (-env "n") = (PowerExt.complexWith E).pow v (env "n") :=
    (R _ _ hF.2.1).2
  have h0 := A.ne_zero _ _ (hi (env "m"))
  refine ⟨inverse_factor_deriv K hF.1 (hi _), by simp [DefinedF, evalF, K.pow_neg_one, hv],
    fun E' hE' hx => ?_, ?_, _, hasStrictDerivAt_inv hv,
    neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp [DefinedF, evalF, K.pow_neg_one, hx, hv, hE' "e", hE' "m", hF.1, hi]
  · simp [DefinedF, evalF, hn, fc.sinh_def, hF.2.2, hi, hm, h0, hv]
  · simp [evalF, K.pow_neg_one, hn, hm]
    generalize (PowerExt.complexWith E).pow v⁻¹ (env "m") = y at *
    field_simp

/-- Off the cut of `(1/x)^m`, that is where `x` is not a negative real number. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex := by
  refine ⟨by simp [Supported, rule54.heads], fun E _ => ⟨cutThin_of_moves (by decide), ?_⟩⟩
  have K := PowerCalc.complexWith E
  have A := Toolkit.PowerAlg.complexWith E
  have R := PowerReciprocal.complexWith E
  have fc := FunCalc.complexWith E
  simp only [CRule.HoldsShapeF, CRule.offCut, rule54, CRule.HoldsShapeOfF]
  refine antiderivSubstHoldsF_deriv (by decide) fun env _ =>
    ⟨fun v => -(PowerExt.complexWith E).pow (env "e" * v) (env "m") * (PowerExt.complexWith E).pow v⁻¹ (env "m"),
      fun v => v⁻¹, fun v hd => ?_⟩
  obtain ⟨hF, hc⟩ := (definedF_cutAway_complex _ _).1 hd
  have hs : v ∈ Complex.slitPlane := by simpa [DefinedF, evalF] using hc
  have hv := Complex.slitPlane_ne_zero hs
  have hi : ∀ p, (PowerExt.complexWith E).powDefined v⁻¹ p := fun p =>
    .inl (reciprocal_mem_slitPlane hs)
  rw [evalF_cutAway]
  simp [DefinedF, evalF, fc.cosh_def] at hF
  have hm := K.pow_eq 2 (inv_ne_zero hv) (p := env "m") (q := env "m" + 2) (by push_cast; ring)
  have hn : (PowerExt.complexWith E).pow v⁻¹ (-env "n") = (PowerExt.complexWith E).pow v (env "n") :=
    (R _ _ hF.2.1).2
  have h0 := A.ne_zero _ _ (hi (env "m"))
  refine ⟨inverse_factor_deriv K hF.1 (hi _), by simp [DefinedF, evalF, K.pow_neg_one, hv],
    fun E' hE' hx => ?_, ?_, _, hasStrictDerivAt_inv hv,
    neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp [DefinedF, evalF, K.pow_neg_one, hx, hv, hE' "e", hE' "m", hF.1, hi]
  · simp [DefinedF, evalF, hn, fc.cosh_def, hF.2.2, hi, hm, h0, hv]
  · simp [evalF, K.pow_neg_one, hn, hm]
    generalize (PowerExt.complexWith E).pow v⁻¹ (env "m") = y at *
    field_simp

/-! ## `cosh(d x^n) / x` over ℂ, #20 -/

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex := by
  refine ⟨by simp [Supported, rule20.heads, Heads.coshIntegral], fun E hE =>
    ⟨cutThin_mul_pow (by decide) (by decide) (by simp [rule20]) (by simp [rule20]) (by decide)
      (by decide), ?_⟩⟩
  have K := PowerCalc.complexWith E
  have chi := S8_5.coshIntegralCalc_complex (hE.single (by simp [rule20.heads]))
  simp only [CRule.HoldsShapeF, CRule.offCut, rule20, CRule.HoldsShapeOfF]
  intro env hcs t hF
  replace hF := hF.mono fun v hv => (definedF_cutAway_complex _ _).1 hv
  rw [evalF_cutAway]
  simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, chi.head, chi.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "n" = n at *
  refine ⟨⟨hF.2, .inl hcs.2⟩, ?_⟩
  have hp := hF.2.1.self_of_nhds
  have ht := K.ne_zero _ _ hp
  obtain ⟨G', hG, hG'⟩ := chi.deriv _ hF.2.2.self_of_nhds
  refine ((hG.comp t ((K.hasDerivAt_var hp).const_mul d)).mul_const n⁻¹).congr_deriv ?_
  change _ = Interp.complex.fn .cosh _ * _
  rw [← hG']
  have := hcs.2
  field_simp

end

end OSR.Rubi.S6_1_12
