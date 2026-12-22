module

public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.TrigExcluded

@[expose] public section

/-!
# Integrands of sin and cos with `y = γ T(a + k x)`

`antiderivSubstHoldsF_line` proves `∫ F dx = κ (∫ H dy)[y = γ T(φ)]` for `φ = a + k x` and a
constant `γ ≠ 0` from facts at one point: where `F` is defined, `T` is an open map, and `F` is `H`
times `κ dy/dx`, written with `Carry`.

`Spot` holds the values at a point `v` and at `y`.  Its lemmas rewrite the parts of an integrand
in `sin` and `cos` that Rubi's rules use, with `δ y = T(φ)`: powers of `T(φ)`, polynomials in
the square of the other function, and an odd power of the other function, which gives the
derivative.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {x N m n : String}
  {cs : List Cond} {F H R R' φ δe κe g : Expr} {env : String → 𝕜} {a k δ γ κ : 𝕜}

/-! ### The rule -/

/-- The values of the parts of a rule: `φ = a + k x`, `g = γ T(φ)`, and the constant factor `κ`. -/
structure Line (I : Interp 𝕜) (P : PowerExt I) (env : String → 𝕜) (x N : String) (o : Op1)
    (φ g κe : Expr) (a k γ κ : 𝕜) : Prop where
  k_ne : k ≠ 0
  γ_ne : γ ≠ 0
  arg : ∀ E, Off env E x N → DefinedF I P E φ ∧ evalF I P E φ = a + k * E x
  sub : ∀ E, Off env E x N → (DefinedF I P E (.app1 o φ) → DefinedF I P E g) ∧
    evalF I P E g = γ * evalF I P E (.app1 o φ)
  factor : Fixed I P env x N κe κ

theorem antiderivSubstHoldsF_line {o : Op1} {T : 𝕜 → 𝕜}
    (hT : ∀ E e, evalF I P E (.app1 o e) = T (evalF I P E e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∃ a k γ κ : 𝕜,
      Line I P env x N o φ g κe a k γ κ ∧
      ∀ v, DefinedF I P (Function.update env x v) F → ∃ τ, HasStrictDerivAt T τ (a + k * v) ∧
        OpenFnAt T (a + k * v) ∧ DefinedF I P (Function.update env x v) (.app1 o φ) ∧
        Carry I P (κ * (τ * (k * γ))) (Function.update env x v)
          (Function.update env x (γ * T (a + k * v))) F H) :
    AntiderivSubstHoldsF I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF
  obtain ⟨a, k, γ, κ, fr, h⟩ := h env hcs
  have hg : ∀ v, evalF I P (Function.update env x v) g = γ * T (a + k * v) := fun v => by
    rw [(fr.sub _ (.update v)).2, hT, (fr.arg _ (.update v)).2, Function.update_self]
  have hat : ∀ v, substAtF I P env [(N, g)] x N v = γ * T (a + k * v) := fun v => by
    simpa [substAtF] using hg v
  obtain ⟨τ, hd, ho, -, hc⟩ := h t hF.self_of_nhds
  have hFt := (hc hF.self_of_nhds).2
  have hl := hasStrictDerivAt_affine a k t
  have hs : ∀ y : 𝕜, HasStrictDerivAt (fun w => γ * w) γ y := fun y => by
    simpa using (hasStrictDerivAt_id y).const_mul γ
  have hdg : HasStrictDerivAt (fun v => γ * T (a + k * v)) (γ * (τ * k)) t :=
    (hd.comp t hl).const_mul γ
  have hopen : 𝓝 (γ * T (a + k * t)) ≤ map (fun v => γ * T (a + k * v)) (𝓝 t) := by
    rw [← (hs (T (a + k * t))).map_nhds_eq fr.γ_ne,
      show (fun v => γ * T (a + k * v)) = (fun w => γ * w) ∘ T ∘ fun v => a + k * v from rfl,
      ← map_map, ← map_map, hl.map_nhds_eq fr.k_ne]
    exact map_mono ho
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (N, H) := by simpa using hi
    refine ⟨hF.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact (fr.sub _ (.update v)).1 (h v hv).choose_spec.2.2.1
    · simp only [hat]
      exact hopen (hF.mono fun v hv => ((h v hv).choose_spec.2.2.2 hv).1)
  · have hE : ∀ v, Off env (substEnvF I P env [N] [(N, g)] Φ x v) x N := fun v m h₁ h₂ => by
      simp [substEnvF, h₁, h₂]
    refine ⟨.of_forall fun v => ⟨(fr.factor _ (hE v)).1, trivial⟩, ?_⟩
    have hΦ := hΦ (N, H) (by simp)
    simp only [hat] at hΦ
    have := (hΦ.comp t hdg.hasDerivAt).const_mul κ
    rw [hFt, show ∀ e : 𝕜, e * (κ * (τ * (k * γ))) = κ * (e * (γ * (τ * k))) from fun e => by ring]
    refine this.congr_of_eventuallyEq (.of_forall fun v => ?_)
    have hN : substEnvF I P env [N] [(N, g)] Φ x v N = Φ N (γ * T (a + k * v)) := by
      simp only [substEnvF, Function.update_of_ne hNx, List.mem_singleton, ite_true, hat]
    change evalF I P (substEnvF I P env [N] _ Φ x v) κe * substEnvF I P env [N] _ Φ x v N = _
    rw [hN, (fr.factor _ (hE v)).2]
    rfl

/-- `g = T(φ) / δ`. -/
theorem Frame.line (K : PowerCalc I P) (fr : Frame I P env x N φ δe κe a k δ κ) (o : Op1) :
    Line I P env x N o φ (.app2 .mul (.app1 o φ) (.pow δe (.int (-1)))) κe a k δ⁻¹ κ :=
  ⟨fr.k_ne, inv_ne_zero fr.δ_ne, fr.arg, fun E hE =>
    ⟨fun h => ⟨h, ((fr.scale.inv K fr.δ_ne) E hE).1⟩, by
      rw [show evalF I P E (.app2 .mul (.app1 o φ) (.pow δe (.int (-1)))) =
        _ * evalF I P E (.pow δe (.int (-1))) from rfl, ((fr.scale.inv K fr.δ_ne) E hE).2,
        mul_comm]⟩, fr.factor⟩

/-! ### The parts of an integrand -/

/-- The values at `v` (assignment `A`) and at `y` (assignment `B`), where `δ y = t`. -/
structure Spot (I : Interp 𝕜) (P : PowerExt I) (A B : String → 𝕜) (x : String) (δe : Expr)
    (δ t : 𝕜) : Prop where
  off : ∀ m, m ≠ x → B m = A m
  δ_ne : δ ≠ 0
  scale : DefinedF I P B δe ∧ evalF I P B δe = δ
  y : δ * B x = t

theorem Frame.spot (fr : Frame I P env x N φ δe κe a k δ κ) (v t : 𝕜) :
    Spot I P (Function.update env x v) (Function.update env x (δ⁻¹ * t)) x δe δ t where
  off m h := by rw [Function.update_of_ne h, Function.update_of_ne h]
  δ_ne := fr.δ_ne
  scale := fr.scale _ (.update _)
  y := by rw [Function.update_self, mul_inv_cancel_left₀ fr.δ_ne]

variable {A B : String → 𝕜} {t s c : 𝕜} {e e' d q : Expr}

theorem evalF_int_pow (K : PowerCalc I P) (E : String → 𝕜) (e : Expr) (j : ℕ) :
    evalF I P E (.pow e (.int j)) = evalF I P E e ^ j := by
  simpa [evalF] using K.pow_int (evalF I P E e) j

theorem definedF_int_pow {E : String → 𝕜} (h : DefinedF I P E e) (j : ℕ) :
    DefinedF I P E (.pow e (.int j)) :=
  ⟨h, trivial, .inl ⟨rfl, j, by simpa [evalF] using I.toInt?_cast j,
    fun h => absurd h (by omega)⟩⟩

namespace Spot

variable (S : Spot I P A B x δe δ t)
include S

theorem var (h : m ≠ x) : Agree I P A B (.var m) (.var m) := .var (S.off m h)

/-- `T(φ) = δ y`. -/
theorem self (hT : evalF I P A e = t) : Agree I P A B e (.app2 .mul δe (.var x)) := fun _ =>
  ⟨⟨S.scale.1, trivial⟩, by
    rw [hT, ← S.y, ← S.scale.2]
    rfl⟩

/-- `d T(φ) = (d δ) y`. -/
theorem scaled (hT : evalF I P A e = t) (hd : Agree I P A B d d) :
    Agree I P A B (.app2 .mul d e) (.app2 .mul (.app2 .mul d δe) (.var x)) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  refine ⟨⟨⟨h₁, S.scale.1⟩, trivial⟩, ?_⟩
  simp only [evalF, h₂, hT, ← S.y, S.scale.2]
  ring

/-- `d T(φ) ^ j = (d δ ^ j) y ^ j` for a numeral `j`. -/
theorem scaled_pow (K : PowerCalc I P) (hT : evalF I P A e = t) (hd : Agree I P A B d d) (j : ℕ) :
    Agree I P A B (.app2 .mul d (.pow e (.int j)))
      (.app2 .mul (.app2 .mul d (.pow δe (.int j))) (.pow (.var x) (.int j))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  refine ⟨⟨⟨h₁, definedF_int_pow S.scale.1 j⟩, definedF_int_pow (e := .var x) trivial j⟩, ?_⟩
  rw [show evalF I P B (.app2 .mul (.app2 .mul d (.pow δe (.int j))) (.pow (.var x) (.int j))) =
    evalF I P B d * evalF I P B (.pow δe (.int j)) * evalF I P B (.pow (.var x) (.int j)) from rfl,
    show evalF I P A (.app2 .mul d (.pow e (.int j))) = evalF I P A d * _ from rfl,
    evalF_int_pow K, evalF_int_pow K, evalF_int_pow K, h₂, hT, ← S.y, S.scale.2, mul_pow]
  simp only [evalF]
  ring

/-- `1 - δ² y²`. -/
theorem quad (K : PowerCalc I P) (hs : s ^ 2 = 1 + -1 * t ^ 2) :
    DefinedF I P B (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow δe (.int 2)))
        (.pow (.var x) (.int 2)))) ∧
      evalF I P B (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow δe (.int 2)))
        (.pow (.var x) (.int 2)))) = s ^ 2 := by
  refine ⟨⟨trivial, ⟨trivial, square_defined S.scale.1⟩, square_defined trivial⟩, ?_⟩
  simp only [evalF, S.scale.2, Int.cast_ofNat, K.pow_two, Int.cast_neg, Int.cast_one, hs, ← S.y]
  ring

/-- `d + e S² = (d + e) - e δ² y²` for the other function `S`. -/
theorem other_sq (K : PowerCalc I P) (hs : s ^ 2 = 1 + -1 * t ^ 2) (hS : evalF I P A q = s)
    (hd : Agree I P A B d d) (he : Agree I P A B e e) :
    Agree I P A B (.app2 .add d (.app2 .mul e (.pow q (.int 2))))
      (.app2 .add (.app2 .add d e) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) e)
        (.pow δe (.int 2))) (.pow (.var x) (.int 2)))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  obtain ⟨h₃, h₄⟩ := he h.2.1
  refine ⟨⟨⟨h₁, h₃⟩, ⟨⟨trivial, h₃⟩, square_defined S.scale.1⟩, square_defined trivial⟩, ?_⟩
  simp only [evalF, S.scale.2, Int.cast_ofNat, K.pow_two, Int.cast_neg, Int.cast_one, h₂, h₄, hS,
    hs, ← S.y]
  ring

/-- `d + e S⁴ = (d + e) - 2 e δ² y² + e δ⁴ y⁴` for the other function `S`. -/
theorem other_fourth (K : PowerCalc I P) (hs : s ^ 2 = 1 + -1 * t ^ 2) (hS : evalF I P A q = s)
    (hd : Agree I P A B d d) (he : Agree I P A B e e) :
    Agree I P A B (.app2 .add d (.app2 .mul e (.pow q (.int 4))))
      (.app2 .add (.app2 .add (.app2 .add d e) (.app2 .mul (.app2 .mul (.app2 .mul
        (.app2 .mul (.int (-1)) (.int 2)) e) (.pow δe (.int 2))) (.pow (.var x) (.int 2))))
        (.app2 .mul (.app2 .mul e (.pow δe (.int 4))) (.pow (.var x) (.int 4)))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  obtain ⟨h₃, h₄⟩ := he h.2.1
  refine ⟨⟨⟨⟨h₁, h₃⟩, ⟨⟨⟨trivial, trivial⟩, h₃⟩, square_defined S.scale.1⟩,
    square_defined trivial⟩, ⟨h₃, definedF_int_pow S.scale.1 4⟩, definedF_int_pow (e := .var x) trivial 4⟩, ?_⟩
  have p4 : ∀ u : 𝕜, P.pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp only [evalF, S.scale.2, Int.cast_ofNat, K.pow_two, p4, Int.cast_neg, Int.cast_one, h₂, h₄,
    hS, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs, ← S.y]
  ring

omit S in
/-- A power with an integer parameter `m = j` as exponent. -/
theorem param (_ : Spot I P A B x δe δ t) (K : PowerCalc I P) {j : ℤ} (hj : A m = j) (h : DefinedF I P A (.pow e (.var m))) :
    evalF I P A e ≠ 0 ∧ evalF I P A (.pow e (.var m)) = evalF I P A e ^ j := by
  obtain ⟨-, -, h | h⟩ := h
  · exact absurd h.1 (by simp [Expr.closed])
  · refine ⟨K.ne_zero _ _ h, ?_⟩
    rw [show evalF I P A (.pow e (.var m)) = P.pow (evalF I P A e) (A m) from rfl, hj, K.pow_int]

omit S in
/-- A power of `w` with an exponent of value `j`. -/
theorem int_pow (_ : Spot I P A B x δe δ t) (K : PowerCalc I P) {j : ℤ} {w : 𝕜} (hR : DefinedF I P B R ∧ evalF I P B R = w)
    (hw : w ≠ 0) (hd : DefinedF I P B d ∧ evalF I P B d = j) :
    DefinedF I P B (.pow R d) ∧ evalF I P B (.pow R d) = w ^ j := by
  refine ⟨⟨hR.1, hd.1, .inr ?_⟩, ?_⟩
  · rw [hR.2, hd.2]
    exact K.int_defined _ _ hw
  · rw [show evalF I P B (.pow R d) = P.pow (evalF I P B R) (evalF I P B d) from rfl, hR.2, hd.2,
      K.pow_int]

/-- `S ^ n = (1 - δ² y²) ^ (n / 2)` for an even `n` and the other function `S`. -/
theorem other_even (K : PowerCalc I P) (hs : s ^ 2 = 1 + -1 * t ^ 2) (hS : evalF I P A q = s)
    {j : ℤ} (hn : A n = ((2 * j : ℤ) : 𝕜)) (hx : n ≠ x) :
    Agree I P A B (.pow q (.var n)) (.pow (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow δe (.int 2))) (.pow (.var x) (.int 2))))
      (.app2 .mul (.var n) (.pow (.int 2) (.int (-1))))) := fun h => by
  obtain ⟨h0, e⟩ := S.param K hn h
  rw [hS] at h0 e
  have := S.int_pow K (d := .app2 .mul (.var n) (.pow (.int 2) (.int (-1)))) (j := j) (S.quad K hs)
    (pow_ne_zero 2 h0) ⟨⟨trivial, trivial, trivial, .inl ⟨rfl, -1, by simp [evalF], by
      simp [evalF]⟩⟩, by
      simp only [evalF, S.off n hx, hn, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat]
      push_cast
      field_simp⟩
  refine ⟨this.1, ?_⟩
  rw [this.2, e, zpow_mul]
  norm_cast

/-- `C ^ m = (1 - δ² y²) ^ ((m - 1) / 2) · C` for an odd `m`. -/
theorem odd (K : PowerCalc I P) (hc : c ^ 2 = 1 + -1 * t ^ 2) (hC : evalF I P A q = c) {j : ℤ}
    (hm : A m = ((2 * j + 1 : ℤ) : 𝕜)) (hx : m ≠ x) :
    Carry I P c A B (.pow q (.var m)) (.pow (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow δe (.int 2))) (.pow (.var x) (.int 2)))) (halfPred m)) :=
  fun h => by
  obtain ⟨h0, e⟩ := S.param K hm h
  rw [hC] at h0 e
  have := S.int_pow K (d := halfPred m) (j := j) (S.quad K hc) (pow_ne_zero 2 h0)
    (Fixed.halfPred (N := x) K hx hx hm B fun m' h' _ => S.off m' h')
  exact ⟨this.1, by rw [this.2, e, zpow_odd]⟩

/-- `tan ^ m · R = y ^ m R' / (1 - δ² y²) ^ ((m + 1) / 2) · δ ^ m C` for an odd `m`. -/
theorem odd_ratio (K : PowerCalc I P) (hc : c ^ 2 = 1 + -1 * t ^ 2)
    (hC : evalF I P A q = t * c⁻¹) (hc0 : c ≠ 0) {j : ℤ} (hm : A m = ((2 * j + 1 : ℤ) : 𝕜))
    (hx : m ≠ x) (hR : Agree I P A B R R') :
    Carry I P (δ ^ (2 * j + 1) * c) A B (.app2 .mul (.pow q (.var m)) R)
      (.app2 .mul (.app2 .mul (.pow (.var x) (.var m)) R') (.pow (.pow (.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow δe (.int 2))) (.pow (.var x) (.int 2))))
        (.app2 .mul (.app2 .add (.var m) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) :=
  fun h => by
  obtain ⟨h0, e⟩ := S.param K hm h.1
  obtain ⟨dR, eR⟩ := hR h.2
  rw [hC] at h0 e
  have ht : t ≠ 0 := left_ne_zero_of_mul h0
  have hy : B x ≠ 0 := right_ne_zero_of_mul (S.y ▸ ht)
  have hδ := S.δ_ne
  have q1 := S.int_pow K (R := .var x) (d := .var m) ⟨trivial, rfl⟩ hy
    ⟨trivial, (S.off m hx).trans hm⟩
  have q2 := S.int_pow K (d := .app2 .mul (.app2 .add (.var m) (.int 1))
    (.pow (.int 2) (.int (-1)))) (j := j + 1) (S.quad K hc) (pow_ne_zero 2 hc0)
    ⟨⟨⟨trivial, trivial⟩, trivial, trivial, .inl ⟨rfl, -1, by simp [evalF], by
      simp [evalF]⟩⟩, by
      simp only [evalF, S.off m hx, hm, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat]
      push_cast
      field_simp
      ring⟩
  have hq := zpow_ne_zero (j + 1) (pow_ne_zero 2 hc0)
  refine ⟨⟨⟨q1.1, dR⟩, q2.1, trivial, .inl ⟨rfl, -1, by simp [evalF], fun _ => q2.2 ▸ hq⟩⟩, ?_⟩
  rw [show evalF I P A (.app2 .mul (.pow q (.var m)) R) = _ * evalF I P A R from rfl,
    show ∀ X Y Z, evalF I P B (.app2 .mul (.app2 .mul X Y) (.pow Z (.int (-1)))) =
      evalF I P B X * evalF I P B Y * P.pow (evalF I P B Z) ((-1 : ℤ) : 𝕜) from fun _ _ _ => rfl,
    q1.2, q2.2, eR, e, Int.cast_neg, Int.cast_one, K.pow_neg_one, ← S.y, mul_zpow, mul_zpow,
    inv_zpow, zpow_odd (c := c), zpow_add_one₀ (pow_ne_zero 2 hc0)]
  have h1 := zpow_ne_zero j (pow_ne_zero 2 hc0)
  field_simp
  simp only [evalF]
  ring

end Spot

/-- `n = 2 j`, if `n / 2` is an integer `j`. -/
theorem even_param (K : PowerCalc I P)
    (h : CondF I P env (.int (.app2 .mul (.var n) (.pow (.int 2) (.int (-1)))))) :
    ∃ j : ℤ, env n = ((2 * j : ℤ) : 𝕜) := by
  obtain ⟨-, j, hj⟩ := h
  refine ⟨j, ?_⟩
  have := (I.toInt?_eq _ _).1 hj
  simp only [evalF, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat] at this
  push_cast
  rw [← this]
  field_simp

/-- `w ^ (m + 1)` for an integer `m`. -/
theorem Fixed.pow_succ (K : PowerCalc I P) {w : 𝕜} (h : Fixed I P env x N e w) (h0 : w ≠ 0)
    {j : ℤ} (h₁ : m ≠ x) (h₂ : m ≠ N) (hm : env m = j) :
    Fixed I P env x N (.pow e (.app2 .add (.var m) (.int 1))) (w ^ j * w) := fun E hE => by
  have e1 : evalF I P E (.app2 .add (.var m) (.int 1)) = ((j + 1 : ℤ) : 𝕜) := by
    simp only [evalF, hE m h₁ h₂, hm]
    push_cast
    ring
  refine ⟨⟨(h E hE).1, ⟨trivial, trivial⟩, .inr ?_⟩, ?_⟩
  · rw [(h E hE).2, e1]
    exact K.int_defined _ _ h0
  · rw [show evalF I P E (.pow e (.app2 .add (.var m) (.int 1))) =
      P.pow (evalF I P E e) (evalF I P E (.app2 .add (.var m) (.int 1))) from rfl, (h E hE).2, e1,
      K.pow_int, zpow_add_one₀ h0]

/-! ### The rules with sin and cos -/

variable {o o₂ : Op1} {T C : 𝕜 → 𝕜} {σ w : 𝕜}

/-- A rule holds if `C(φ) ≠ 0` wherever `F` is defined, and `F` carries `r C(φ)`. -/
theorem Frame.first_order (fr : Frame I P env x N φ δe κe a k δ κ) (r : 𝕜)
    (hS : FirstOrder T C σ 1 (-1)) (hκ : κ * σ * k = δ * r)
    (hd : ∀ E, DefinedF I P E φ → DefinedF I P E (.app1 o φ))
    (h : ∀ v, DefinedF I P (Function.update env x v) F → C (a + k * v) ≠ 0 ∧
      (Spot I P (Function.update env x v) (Function.update env x (δ⁻¹ * T (a + k * v))) x δe δ
        (T (a + k * v)) → evalF I P (Function.update env x v) φ = a + k * v →
        Carry I P (r * C (a + k * v)) (Function.update env x v)
          (Function.update env x (δ⁻¹ * T (a + k * v))) F H)) (v : 𝕜)
    (hF : DefinedF I P (Function.update env x v) F) : ∃ τ, HasStrictDerivAt T τ (a + k * v) ∧
      OpenFnAt T (a + k * v) ∧ DefinedF I P (Function.update env x v) (.app1 o φ) ∧
      Carry I P (κ * (τ * (k * δ⁻¹))) (Function.update env x v)
        (Function.update env x (δ⁻¹ * T (a + k * v))) F H := by
  obtain ⟨hc, hc'⟩ := h v hF
  have hφ := fr.arg _ (.update v)
  rw [Function.update_self] at hφ
  refine ⟨_, hS.deriv _, hS.open_of_ne hc, hd _ hφ.1, ?_⟩
  have : κ * (σ * C (a + k * v) * (k * δ⁻¹)) = r * C (a + k * v) := by
    have := fr.δ_ne
    rw [show κ * (σ * C (a + k * v) * (k * δ⁻¹)) = κ * σ * k * C (a + k * v) * δ⁻¹ by ring, hκ]
    field_simp
  rw [this]
  exact hc' (fr.spot v _) hφ.2

/-- A power of `G(φ)` with a parameter as exponent is defined in `F`. -/
theorem Frame.ne_of_pow (fr : Frame I P env x N φ δe κe a k δ κ) (K : PowerCalc I P)
    {G : 𝕜 → 𝕜} (hG : ∀ E e, evalF I P E (.app1 o₂ e) = G (evalF I P E e)) (m : String) {v : 𝕜}
    (ho : (Expr.pow (.app1 o₂ φ) (.var m)).occurs F = true)
    (hF : DefinedF I P (Function.update env x v) F) : G (a + k * v) ≠ 0 := by
  obtain ⟨-, -, h | h⟩ := (definedF_of_occurs rfl F ho).1 hF
  · exact absurd h.1 (by simp [Expr.closed])
  · have := K.ne_zero _ _ h
    rwa [hG, (fr.arg _ (.update v)).2, Function.update_self] at this

/-- `tan φ` is defined in `F`. -/
theorem Frame.ne_of_tan (fr : Frame I P env x N φ δe κe a k δ κ) (A : FunCalc I) {v : 𝕜}
    (ho : (Expr.app1 .tan φ).occurs F = true)
    (hF : DefinedF I P (Function.update env x v) F) : I.cos (a + k * v) ≠ 0 := by
  have := A.tan_ne _ ((definedF_of_occurs rfl F ho).1 hF).2
  rwa [(fr.arg _ (.update v)).2, Function.update_self] at this

/-- `cot φ` is defined in `F`. -/
theorem Frame.ne_of_cot (fr : Frame I P env x N φ δe κe a k δ κ) (A : FunCalc I) {v : 𝕜}
    (ho : (Expr.app1 .cot φ).occurs F = true)
    (hF : DefinedF I P (Function.update env x v) F) : I.sin (a + k * v) ≠ 0 := by
  have := A.cot_ne _ ((definedF_of_occurs rfl F ho).1 hF).2
  rwa [(fr.arg _ (.update v)).2, Function.update_self] at this

end OSR.FractionalPower
