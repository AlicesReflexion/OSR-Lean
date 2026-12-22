module

public import OSR.ComplexArctan
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.WithExt
public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticF
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Lemmas for the rules with `EllipticF` and `EllipticE`

`EllipticCalc I F E DF DE` collects what the proofs use about the elliptic integrals of an
interpretation, and `EllipticRoot I P` what they use about its square root;
`EllipticCalc.real`/`.complex` and `EllipticRoot.real`/`.complex` establish both, so one proof
serves both domains.

The integrand of each rule determines where its result is defined.  For an amplitude `e + f x`
this needs a condition on the parameter `m`, which differs between the domains: `FullF`/`FullE`
say that the function is defined at all amplitudes with `1 - m sin² φ` in the domain of the square
root.  Over ℝ they hold for `m < 1` and `m ≤ 1`; over ℂ for `m ≠ 1` and for every `m`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Facts about the square root of an interpretation, beyond those of `InvCalc`. -/
structure EllipticRoot (I : Interp 𝕜) (P : PowerExt I) : Prop where
  sq : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u
  pos : ∀ d, I.lt 0 d → I.rootDefined d 2 ∧ d ≠ 0
  mul : ∀ d u, I.lt 0 d → I.rootDefined (d * u) 2 →
    I.rootDefined u 2 ∧ I.root (d * u) 2 = I.root d 2 * I.root u 2
  /-- The square root is not defined all around `0`. -/
  zero : ¬ ∀ᶠ z in 𝓝 (0 : 𝕜), I.rootDefined z 2
  root_sq : ∀ u, I.rootDefined u 2 → u ≠ 0 → I.root u 2 = P.pow u 4⁻¹ ^ 2
  /-- `√√u = u^(1/4)`. -/
  quarter : ∀ u, I.rootDefined u 2 → u ≠ 0 → I.root (I.root u 2) 2 = P.pow u 4⁻¹
  quarter_inv : ∀ u, I.rootDefined u 2 → u ≠ 0 → I.root (I.root u 2)⁻¹ 2 = (P.pow u 4⁻¹)⁻¹
  /-- Where the power `n/4`, `n` odd, is defined, so is the square root. -/
  of_quarter : ∀ u (n : ℤ), n % 2 = 1 → P.powDefined u (n * 4⁻¹) → I.rootDefined u 2
  not_quarter : ∀ n k : ℤ, n % 2 = 1 → I.toInt? (n * 4⁻¹) ≠ some k
  defined : ∀ u p, I.rootDefined u 2 → u ≠ 0 → P.powDefined u p
  two_ne : (2 : 𝕜) ≠ 0
  one_pos : I.lt 0 1
  root_one : I.root 1 2 = 1
  neg_pos : ∀ c, I.lt c 0 → I.lt 0 (-c)

/-- `I` reads `EllipticF[φ, m]` as `F φ m`, defined where `DF φ m`, and `EllipticE[φ, m]` as
`E φ m`, defined where `DE φ m`. -/
structure EllipticCalc (I : Interp 𝕜) (F E : 𝕜 → 𝕜 → 𝕜) (DF DE : 𝕜 → 𝕜 → Prop) : Prop where
  derivF : ∀ φ m, DF φ m →
    HasDerivAt (fun z => F z m) (I.root (1 - m * I.sin φ ^ 2) 2)⁻¹ φ
  derivE : ∀ φ m, DE φ m → HasDerivAt (fun z => E z m) (I.root (1 - m * I.sin φ ^ 2) 2) φ
  toE : ∀ φ m, DF φ m → DE φ m
  sin : ∀ u, HasDerivAt I.sin (I.cos u) u
  cos : ∀ u, HasDerivAt I.cos (-I.sin u) u
  sq : ∀ u, I.sin u ^ 2 + I.cos u ^ 2 = 1
  /-- `sin u = 1 - 2 sin² ((u - π/2)/2)`. -/
  sin_sub : ∀ u, I.sin u = 1 - 2 * I.sin (2⁻¹ * (u - I.pi * 2⁻¹)) ^ 2
  /-- `sin u = -1 + 2 sin² ((u + π/2)/2)`. -/
  sin_add : ∀ u, I.sin u = -1 + 2 * I.sin (2⁻¹ * (u + I.pi * 2⁻¹)) ^ 2
  sin_arcsin : ∀ y, I.fnDefined .arcsin y → I.sin (I.fn .arcsin y) = y
  half_arcsin : ∀ y, I.fnDefined .arcsin y →
    1 - 2 * I.sin (2⁻¹ * I.fn .arcsin y) ^ 2 = I.root (1 - y ^ 2) 2
  half_arctan : ∀ y, I.rootDefined (1 + y ^ 2) 2 → 1 + y ^ 2 ≠ 0 →
    1 - 2 * I.sin (2⁻¹ * I.arctan y) ^ 2 = (I.root (1 + y ^ 2) 2)⁻¹
  arctan : ∀ y, I.rootDefined (1 + y ^ 2) 2 → 1 + y ^ 2 ≠ 0 →
    I.arctanDefined y ∧ HasDerivAt I.arctan (1 + y ^ 2)⁻¹ y
  arcsin : ∀ y, I.rootDefined (1 - y ^ 2) 2 → 1 - y ^ 2 ≠ 0 →
    I.fnDefined .arcsin y ∧ HasDerivAt (I.fn .arcsin) (I.root (1 - y ^ 2) 2)⁻¹ y
  arccos : ∀ y, I.rootDefined (1 - y ^ 2) 2 → 1 - y ^ 2 ≠ 0 →
    I.fnDefined .arccos y ∧ HasDerivAt (I.fn .arccos) (-(I.root (1 - y ^ 2) 2)⁻¹) y ∧
      I.cos (I.fn .arccos y) = y
  dom_arcsin : ∀ y m, I.rootDefined (1 - y ^ 2) 2 → 1 - y ^ 2 ≠ 0 →
    I.rootDefined (1 - m * y ^ 2) 2 → 1 - m * y ^ 2 ≠ 0 → DF (I.fn .arcsin y) m
  dom_half_arcsin : ∀ y, I.rootDefined (1 - y ^ 2) 2 → 1 - y ^ 2 ≠ 0 →
    DF (2⁻¹ * I.fn .arcsin y) 2
  dom_half_arctan : ∀ y, I.rootDefined (1 + y ^ 2) 2 → 1 + y ^ 2 ≠ 0 → DF (2⁻¹ * I.arctan y) 2

/-- `F(φ | m)` is defined at every `φ` where its integrand is. -/
def FullF (I : Interp 𝕜) (DF : 𝕜 → 𝕜 → Prop) (m : 𝕜) : Prop :=
  ∀ φ, I.rootDefined (1 - m * I.sin φ ^ 2) 2 → 1 - m * I.sin φ ^ 2 ≠ 0 → DF φ m

/-- `E(φ | m)` is defined where its integrand is defined all around `φ`. -/
def FullE (I : Interp 𝕜) (DE : 𝕜 → 𝕜 → Prop) (m : 𝕜) : Prop :=
  ∀ φ, (∀ᶠ z in 𝓝 φ, I.rootDefined (1 - m * I.sin z ^ 2) 2) → DE φ m

/-- A radicand that is not constant near `t` to first order has no zero where its root is defined
all around. -/
theorem EllipticRoot.radicand_ne {I : Interp 𝕜} {P : PowerExt I} [CompleteSpace 𝕜]
    (R : EllipticRoot I P) {f : 𝕜 → 𝕜} {f' t : 𝕜} (hd : HasStrictDerivAt f f' t) (h0 : f' ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (f v) 2) : f t ≠ 0 := by
  intro hf
  refine R.zero ?_
  rw [← hf, ← hd.map_nhds_eq h0]
  exact h

theorem EllipticRoot.root_ne {I : Interp 𝕜} {P : PowerExt I} (R : EllipticRoot I P) {u : 𝕜}
    (h : I.rootDefined u 2) (h0 : u ≠ 0) : I.root u 2 ≠ 0 := fun hr => h0 (by
  rw [← R.sq u h, hr]; ring)

/-- The powers with exponent `n/4`, in terms of `s = u^(1/4)`. -/
theorem EllipticRoot.quarters {I : Interp 𝕜} {P : PowerExt I} (R : EllipticRoot I P)
    (A : PowerAlg I P) {u : 𝕜} (h : I.rootDefined u 2) (h0 : u ≠ 0) :
    ∃ s, s ≠ 0 ∧ I.root u 2 = s ^ 2 ∧ I.root (I.root u 2) 2 = s ∧ I.root (I.root u 2)⁻¹ 2 = s⁻¹ ∧
      u = s ^ 4 ∧ ∀ n : ℤ, P.pow u (n * 4⁻¹) = s ^ n := by
  have hd := R.defined u 4⁻¹ h h0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hn : ∀ n : ℤ, P.pow u (n * 4⁻¹) = P.pow u 4⁻¹ ^ n := fun n => by
    rw [mul_comm]; exact (A.mul_int u 4⁻¹ n hd).2
  have hroot : I.root u 2 = P.pow u 4⁻¹ ^ 2 := R.root_sq u h h0
  refine ⟨_, A.ne_zero _ _ hd, hroot, R.quarter u h h0, R.quarter_inv u h h0, ?_, hn⟩
  calc u = I.root u 2 ^ 2 := (R.sq u h).symm
    _ = _ := by rw [hroot]; ring

/-- A power with exponent `n/4`, `n` odd, of a positive multiple of `u`. -/
theorem EllipticRoot.split_quarter {I : Interp 𝕜} {P : PowerExt I} (R : EllipticRoot I P)
    (K : PowerCalc I P) (A : PowerAlg I P) {a u : 𝕜} {n : ℤ} (hn : n % 2 = 1) (ha : I.lt 0 a)
    (h : P.powDefined (a * u) (n * 4⁻¹)) :
    I.rootDefined u 2 ∧ u ≠ 0 ∧ P.powDefined a (n * 4⁻¹) ∧ P.pow a (n * 4⁻¹) ≠ 0 ∧
      P.pow (a * u) (n * 4⁻¹) = P.pow a (n * 4⁻¹) * P.pow u (n * 4⁻¹) := by
  have hu := (R.mul a u ha (R.of_quarter _ n hn h)).1
  have h0 := right_ne_zero_of_mul (K.ne_zero _ _ h)
  obtain ⟨h1, h2⟩ := A.mul_base a u _ (Or.inr ha) h (R.defined u _ hu h0)
  exact ⟨hu, h0, h1, A.ne_zero _ _ h1, h2⟩

namespace EllipticCalc

variable {I : Interp 𝕜} {P : PowerExt I} {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

/-! ### Amplitudes `e + f v`

The integrand is a function of `r v = D (1 - m sin² (e + f v))` with `D > 0`. -/

theorem affine_E (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P) {e f m D t : 𝕜}
    {g r : 𝕜 → 𝕜} (hf : f ≠ 0) (hD : I.lt 0 D) (hm : FullE I DE m) (hg : ∀ v, g v = e + f * v)
    (hr : ∀ v, r v = D * (1 - m * I.sin (g v) ^ 2)) (h : ∀ᶠ v in 𝓝 t, I.rootDefined (r v) 2) :
    (∀ᶠ v in 𝓝 t, DE (g v) m) ∧
      HasDerivAt (fun v => E (g v) m) (I.root (r t) 2 / I.root D 2 * f) t := by
  have h1 : ∀ᶠ v in 𝓝 t, DE (g v) m := by
    refine h.eventually_nhds.mono fun v hv => hm _ ?_
    have hc : Tendsto (fun z => (z - e) / f) (𝓝 (g v)) (𝓝 v) := by
      have : ContinuousAt (fun z => (z - e) / f) (g v) := by fun_prop
      have he : (g v - e) / f = v := by rw [hg]; field_simp; ring
      rw [ContinuousAt, he] at this
      exact this
    refine (hc.eventually hv).mono fun z hz => ?_
    rw [hr, hg, mul_div_cancel₀ _ hf, add_sub_cancel] at hz
    exact (R.mul _ _ hD hz).1
  have hgd : HasDerivAt g f t := by
    rw [show g = fun v => e + f * v from funext hg]
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  refine ⟨h1, ((C.derivE _ _ h1.self_of_nhds).comp t hgd).congr_deriv ?_⟩
  have h2 := h.self_of_nhds
  rw [hr] at h2 ⊢
  rw [(R.mul _ _ hD h2).2, mul_div_cancel_left₀ _ (R.root_ne (R.pos D hD).1 (R.pos D hD).2)]

theorem affine_F (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P) {e f m D t : 𝕜}
    {g r : 𝕜 → 𝕜} (hD : I.lt 0 D) (hm : FullF I DF m) (hg : ∀ v, g v = e + f * v)
    (hr : ∀ v, r v = D * (1 - m * I.sin (g v) ^ 2)) (h : ∀ᶠ v in 𝓝 t, I.rootDefined (r v) 2)
    (h0 : ∀ᶠ v in 𝓝 t, I.root (r v) 2 ≠ 0) :
    (∀ᶠ v in 𝓝 t, DF (g v) m) ∧
      HasDerivAt (fun v => F (g v) m) (I.root D 2 / I.root (r t) 2 * f) t := by
  have h1 : ∀ᶠ v in 𝓝 t, DF (g v) m := by
    refine (h.and h0).mono fun v ⟨hv, hv0⟩ => ?_
    rw [hr] at hv hv0
    obtain ⟨h2, h3⟩ := R.mul _ _ hD hv
    refine hm _ h2 fun h4 => hv0 ?_
    rw [h3, h4, ← pow_eq_zero_iff two_ne_zero, mul_pow, R.sq 0 (h4 ▸ h2), mul_zero]
  have hgd : HasDerivAt g f t := by
    rw [show g = fun v => e + f * v from funext hg]
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  refine ⟨h1, ((C.derivF _ _ h1.self_of_nhds).comp t hgd).congr_deriv ?_⟩
  have h2 := h.self_of_nhds
  have h3 := h0.self_of_nhds
  rw [hr] at h2 h3 ⊢
  rw [(R.mul _ _ hD h2).2] at h3 ⊢
  have := left_ne_zero_of_mul h3
  have := right_ne_zero_of_mul h3
  field_simp

/-! ### Amplitudes `arcsin (q v)` and `arccos (q v)`

The integrand is a function of `r v = c (1 - q² v²)` and `s v`, with `c > 0` and `a > 0`:
`s v = a (1 - m q² v²)` for `arcsin`, and `s v = a (1 - m (1 - q² v²))` for `arccos`. -/

section arc

variable {a c m q t : 𝕜} {r s : 𝕜 → 𝕜}

/-- Where `√r` is defined and not zero. -/
theorem arc_dom (R : EllipticRoot I P) (hc : I.lt 0 c) {y r : 𝕜} (hr : r = c * (1 - y ^ 2))
    (h : I.rootDefined r 2) (h0 : I.root r 2 ≠ 0) :
    I.rootDefined (1 - y ^ 2) 2 ∧ 1 - y ^ 2 ≠ 0 ∧
      I.root r 2 = I.root c 2 * I.root (1 - y ^ 2) 2 := by
  subst hr
  obtain ⟨h1, h2⟩ := R.mul _ _ hc h
  refine ⟨h1, fun h4 => h0 ?_, h2⟩
  rw [h2, h4, ← pow_eq_zero_iff two_ne_zero, mul_pow, R.sq 0 (h4 ▸ h1), mul_zero]

theorem arcsin_F (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P) (hc : I.lt 0 c)
    (ha : I.lt 0 a) (hr : ∀ v, r v = c * (1 - (q * v) ^ 2))
    (hs : ∀ v, s v = a * (1 - m * (q * v) ^ 2))
    (h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (r v) 2) (n1 : ∀ᶠ v in 𝓝 t, I.root (r v) 2 ≠ 0)
    (h2 : ∀ᶠ v in 𝓝 t, I.rootDefined (s v) 2) (n2 : ∀ᶠ v in 𝓝 t, I.root (s v) 2 ≠ 0) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (q * v)) ∧
      (∀ᶠ v in 𝓝 t, DF (I.fn .arcsin (q * v)) m) ∧
      HasDerivAt (fun v => F (I.fn .arcsin (q * v)) m)
        (I.root a 2 / I.root (s t) 2 * (I.root c 2 / I.root (r t) 2) * q) t := by
  have key : ∀ v, I.rootDefined (r v) 2 → I.root (r v) 2 ≠ 0 → I.rootDefined (s v) 2 →
      I.root (s v) 2 ≠ 0 → I.rootDefined (1 - m * (q * v) ^ 2) 2 ∧ 1 - m * (q * v) ^ 2 ≠ 0 ∧
        I.root (s v) 2 = I.root a 2 * I.root (1 - m * (q * v) ^ 2) 2 := by
    intro v _ _ h3 h4
    rw [hs] at h3 h4 ⊢
    obtain ⟨h5, h6⟩ := R.mul _ _ ha h3
    refine ⟨h5, fun h7 => h4 ?_, h6⟩
    rw [h6, h7, ← pow_eq_zero_iff two_ne_zero, mul_pow, R.sq 0 (h7 ▸ h5), mul_zero]
  have hd : ∀ᶠ v in 𝓝 t, DF (I.fn .arcsin (q * v)) m := by
    filter_upwards [h1, n1, h2, n2] with v a1 a2 a3 a4
    obtain ⟨b1, b2, -⟩ := arc_dom R hc (hr v) a1 a2
    obtain ⟨b3, b4, -⟩ := key v a1 a2 a3 a4
    exact C.dom_arcsin _ _ b1 b2 b3 b4
  refine ⟨?_, hd, ?_⟩
  · filter_upwards [h1, n1] with v a1 a2
    obtain ⟨b1, b2, -⟩ := arc_dom R hc (hr v) a1 a2
    exact (C.arcsin _ b1 b2).1
  obtain ⟨b1, b2, b3⟩ := arc_dom R hc (hr t) h1.self_of_nhds n1.self_of_nhds
  obtain ⟨b4, b5, b6⟩ := key t h1.self_of_nhds n1.self_of_nhds h2.self_of_nhds n2.self_of_nhds
  obtain ⟨b7, b8⟩ := C.arcsin _ b1 b2
  have hq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  refine ((C.derivF _ _ hd.self_of_nhds).comp t (b8.comp t hq)).congr_deriv ?_
  rw [C.sin_arcsin _ b7, b3, b6]
  have := R.root_ne (R.pos a ha).1 (R.pos a ha).2
  have := R.root_ne (R.pos c hc).1 (R.pos c hc).2
  have := R.root_ne b1 b2
  have := R.root_ne b4 b5
  field_simp

theorem arcsin_E [CompleteSpace 𝕜] (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P)
    (hc : I.lt 0 c) (ha : I.lt 0 a) (hr : ∀ v, r v = c * (1 - (q * v) ^ 2))
    (hs : ∀ v, s v = a * (1 - m * (q * v) ^ 2))
    (h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (r v) 2) (n1 : ∀ᶠ v in 𝓝 t, I.root (r v) 2 ≠ 0)
    (h2 : ∀ᶠ v in 𝓝 t, I.rootDefined (s v) 2) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (q * v)) ∧
      (∀ᶠ v in 𝓝 t, DE (I.fn .arcsin (q * v)) m) ∧
      HasDerivAt (fun v => E (I.fn .arcsin (q * v)) m)
        (I.root (s t) 2 / I.root a 2 * (I.root c 2 / I.root (r t) 2) * q) t := by
  have h3 : ∀ᶠ v in 𝓝 t, I.rootDefined (1 - m * (q * v) ^ 2) 2 := h2.mono fun v hv => by
    rw [hs] at hv; exact (R.mul _ _ ha hv).1
  have h4 : ∀ᶠ v in 𝓝 t, 1 - m * (q * v) ^ 2 ≠ 0 := h3.eventually_nhds.mono fun v hv h0 => by
    have hq : HasStrictDerivAt (fun v => q * v) q v := by
      simpa using (hasStrictDerivAt_id v).const_mul q
    have h5 := left_ne_zero_of_mul (fun h => by rw [h] at h0; simp at h0 :
      m * (q * v) ^ 2 ≠ 0)
    have h6 : q * v ≠ 0 := fun h => by rw [h] at h0; simp at h0
    refine R.radicand_ne (((hq.pow 2).const_mul m).const_sub 1) ?_ hv h0
    simp [h5, left_ne_zero_of_mul h6, right_ne_zero_of_mul h6, R.two_ne]
  have hd : ∀ᶠ v in 𝓝 t, DE (I.fn .arcsin (q * v)) m := by
    filter_upwards [h1, n1, h3, h4] with v a1 a2 a3 a4
    obtain ⟨b1, b2, -⟩ := arc_dom R hc (hr v) a1 a2
    exact C.toE _ _ (C.dom_arcsin _ _ b1 b2 a3 a4)
  refine ⟨?_, hd, ?_⟩
  · filter_upwards [h1, n1] with v a1 a2
    obtain ⟨b1, b2, -⟩ := arc_dom R hc (hr v) a1 a2
    exact (C.arcsin _ b1 b2).1
  obtain ⟨b1, b2, b3⟩ := arc_dom R hc (hr t) h1.self_of_nhds n1.self_of_nhds
  obtain ⟨b7, b8⟩ := C.arcsin _ b1 b2
  have hq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  refine ((C.derivE _ _ hd.self_of_nhds).comp t (b8.comp t hq)).congr_deriv ?_
  have h5 := h2.self_of_nhds
  rw [hs] at h5
  rw [C.sin_arcsin _ b7, b3, hs, (R.mul _ _ ha h5).2]
  have := R.root_ne (R.pos a ha).1 (R.pos a ha).2
  have := R.root_ne (R.pos c hc).1 (R.pos c hc).2
  have := R.root_ne b1 b2
  field_simp

theorem sin_arccos_sq (C : EllipticCalc I F E DF DE) {y : 𝕜} (h : I.cos (I.fn .arccos y) = y) :
    I.sin (I.fn .arccos y) ^ 2 = 1 - y ^ 2 := by
  have := C.sq (I.fn .arccos y)
  rw [h] at this
  linear_combination this

theorem arccos_F (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P) (hc : I.lt 0 c)
    (ha : I.lt 0 a) (hm : FullF I DF m) (hr : ∀ v, r v = c * (1 - (q * v) ^ 2))
    (hs : ∀ v, s v = a * (1 - m * (1 - (q * v) ^ 2)))
    (h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (r v) 2) (n1 : ∀ᶠ v in 𝓝 t, I.root (r v) 2 ≠ 0)
    (h2 : ∀ᶠ v in 𝓝 t, I.rootDefined (s v) 2) (n2 : ∀ᶠ v in 𝓝 t, I.root (s v) 2 ≠ 0) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arccos (q * v)) ∧
      (∀ᶠ v in 𝓝 t, DF (I.fn .arccos (q * v)) m) ∧
      HasDerivAt (fun v => F (I.fn .arccos (q * v)) m)
        (-(I.root a 2 / I.root (s t) 2 * (I.root c 2 / I.root (r t) 2) * q)) t := by
  have key : ∀ v, I.rootDefined (s v) 2 → I.root (s v) 2 ≠ 0 →
      I.rootDefined (1 - m * (1 - (q * v) ^ 2)) 2 ∧ 1 - m * (1 - (q * v) ^ 2) ≠ 0 ∧
        I.root (s v) 2 = I.root a 2 * I.root (1 - m * (1 - (q * v) ^ 2)) 2 := by
    intro v h3 h4
    rw [hs] at h3 h4 ⊢
    obtain ⟨h5, h6⟩ := R.mul _ _ ha h3
    refine ⟨h5, fun h7 => h4 ?_, h6⟩
    rw [h6, h7, ← pow_eq_zero_iff two_ne_zero, mul_pow, R.sq 0 (h7 ▸ h5), mul_zero]
  have hd : ∀ᶠ v in 𝓝 t, DF (I.fn .arccos (q * v)) m := by
    filter_upwards [h1, n1, h2, n2] with v a1 a2 a3 a4
    obtain ⟨b1, b2, -⟩ := arc_dom R hc (hr v) a1 a2
    obtain ⟨b3, b4, -⟩ := key v a3 a4
    rw [← C.sin_arccos_sq (C.arccos _ b1 b2).2.2] at b3 b4
    exact hm _ b3 b4
  refine ⟨?_, hd, ?_⟩
  · filter_upwards [h1, n1] with v a1 a2
    obtain ⟨b1, b2, -⟩ := arc_dom R hc (hr v) a1 a2
    exact (C.arccos _ b1 b2).1
  obtain ⟨b1, b2, b3⟩ := arc_dom R hc (hr t) h1.self_of_nhds n1.self_of_nhds
  obtain ⟨b4, b5, b6⟩ := key t h2.self_of_nhds n2.self_of_nhds
  obtain ⟨b7, b8, b9⟩ := C.arccos _ b1 b2
  have hq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  refine ((C.derivF _ _ hd.self_of_nhds).comp t (b8.comp t hq)).congr_deriv ?_
  rw [C.sin_arccos_sq b9, b3, b6]
  have := R.root_ne (R.pos a ha).1 (R.pos a ha).2
  have := R.root_ne (R.pos c hc).1 (R.pos c hc).2
  have := R.root_ne b1 b2
  have := R.root_ne b4 b5
  field_simp

theorem arccos_E (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P) (hc : I.lt 0 c)
    (ha : I.lt 0 a) (hq0 : q ≠ 0) (hm : FullE I DE m) (hr : ∀ v, r v = c * (1 - (q * v) ^ 2))
    (hs : ∀ v, s v = a * (1 - m * (1 - (q * v) ^ 2)))
    (h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (r v) 2) (n1 : ∀ᶠ v in 𝓝 t, I.root (r v) 2 ≠ 0)
    (h2 : ∀ᶠ v in 𝓝 t, I.rootDefined (s v) 2) :
    (∀ᶠ v in 𝓝 t, I.fnDefined .arccos (q * v)) ∧
      (∀ᶠ v in 𝓝 t, DE (I.fn .arccos (q * v)) m) ∧
      HasDerivAt (fun v => E (I.fn .arccos (q * v)) m)
        (-(I.root (s t) 2 / I.root a 2 * (I.root c 2 / I.root (r t) 2) * q)) t := by
  have hd : ∀ᶠ v in 𝓝 t, DE (I.fn .arccos (q * v)) m := by
    filter_upwards [h1, n1, h2.eventually_nhds] with v a1 a2 a3
    obtain ⟨b1, b2, -⟩ := arc_dom R hc (hr v) a1 a2
    refine hm _ ?_
    have hct : Tendsto (fun z => I.cos z / q) (𝓝 (I.fn .arccos (q * v))) (𝓝 v) := by
      have := ((C.cos (I.fn .arccos (q * v))).continuousAt).div_const q
      rwa [ContinuousAt, (C.arccos _ b1 b2).2.2, mul_div_cancel_left₀ _ hq0] at this
    refine (hct.eventually a3).mono fun z hz => ?_
    rw [hs, mul_div_cancel₀ _ hq0, show 1 - I.cos z ^ 2 = I.sin z ^ 2 by
      linear_combination -C.sq z] at hz
    exact (R.mul _ _ ha hz).1
  refine ⟨?_, hd, ?_⟩
  · filter_upwards [h1, n1] with v a1 a2
    obtain ⟨b1, b2, -⟩ := arc_dom R hc (hr v) a1 a2
    exact (C.arccos _ b1 b2).1
  obtain ⟨b1, b2, b3⟩ := arc_dom R hc (hr t) h1.self_of_nhds n1.self_of_nhds
  obtain ⟨b7, b8, b9⟩ := C.arccos _ b1 b2
  have hq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  refine ((C.derivE _ _ hd.self_of_nhds).comp t (b8.comp t hq)).congr_deriv ?_
  have h5 := h2.self_of_nhds
  rw [hs] at h5
  rw [C.sin_arccos_sq b9, b3, hs, (R.mul _ _ ha h5).2]
  have := R.root_ne (R.pos a ha).1 (R.pos a ha).2
  have := R.root_ne (R.pos c hc).1 (R.pos c hc).2
  have := R.root_ne b1 b2
  field_simp

end arc

/-! ### Half-angle amplitudes, parameter `2`

`1 - 2 sin² (θ/2) = cos θ`, which for `θ = arcsin y` and `θ = arctan y` is `√(1 - y²)` and
`1/√(1 + y²)`.  `s` is `(1 ∓ y²)^(1/4)`. -/

theorem half_arcsin_deriv (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P)
    (A : PowerAlg I P) {q t : 𝕜} (h : I.rootDefined (1 - (q * t) ^ 2) 2)
    (h0 : 1 - (q * t) ^ 2 ≠ 0) :
    ∃ s, s ≠ 0 ∧ (∀ n : ℤ, P.pow (1 - (q * t) ^ 2) (n * 4⁻¹) = s ^ n) ∧
      HasDerivAt (fun v => F (2⁻¹ * I.fn .arcsin (q * v)) 2) (2⁻¹ * q * (s ^ 3)⁻¹) t ∧
      HasDerivAt (fun v => E (2⁻¹ * I.fn .arcsin (q * v)) 2) (2⁻¹ * q * s⁻¹) t := by
  obtain ⟨s, hs, e1, e2, -, -, e3⟩ := R.quarters A h h0
  obtain ⟨hd, h1⟩ := C.arcsin _ h h0
  have hD := C.dom_half_arcsin _ h h0
  have hq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have hg : HasDerivAt (fun v => 2⁻¹ * I.fn .arcsin (q * v)) _ t := (h1.comp t hq).const_mul 2⁻¹
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  refine ⟨s, hs, e3, (HasDerivAt.comp (h₂ := fun z => F z 2) t (C.derivF _ _ hD) hg).congr_deriv ?_,
    (HasDerivAt.comp (h₂ := fun z => E z 2) t (C.derivE _ _ (C.toE _ _ hD)) hg).congr_deriv ?_⟩ <;>
  · rw [C.half_arcsin _ hd, e2, e1]
    field_simp

theorem half_arctan_deriv (C : EllipticCalc I F E DF DE) (R : EllipticRoot I P)
    (A : PowerAlg I P) {q t : 𝕜} (h : I.rootDefined (1 + (q * t) ^ 2) 2)
    (h0 : 1 + (q * t) ^ 2 ≠ 0) :
    ∃ s, s ≠ 0 ∧ (∀ n : ℤ, P.pow (1 + (q * t) ^ 2) (n * 4⁻¹) = s ^ n) ∧
      HasDerivAt (fun v => F (2⁻¹ * I.arctan (q * v)) 2) (2⁻¹ * q * (s ^ 3)⁻¹) t ∧
      HasDerivAt (fun v => E (2⁻¹ * I.arctan (q * v)) 2) (2⁻¹ * q * (s ^ 5)⁻¹) t := by
  obtain ⟨s, hs, -, -, e2, e4, e3⟩ := R.quarters A h h0
  obtain ⟨-, h1⟩ := C.arctan _ h h0
  have hD := C.dom_half_arctan _ h h0
  have hq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have hg : HasDerivAt (fun v => 2⁻¹ * I.arctan (q * v)) _ t := (h1.comp t hq).const_mul 2⁻¹
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  refine ⟨s, hs, e3, (HasDerivAt.comp (h₂ := fun z => F z 2) t (C.derivF _ _ hD) hg).congr_deriv ?_,
    (HasDerivAt.comp (h₂ := fun z => E z 2) t (C.derivE _ _ (C.toE _ _ hD)) hg).congr_deriv ?_⟩ <;>
  · rw [C.half_arctan _ h h0, e2, e4]
    field_simp

end EllipticCalc

/-! ### Over ℝ -/

theorem intValue?_two_real : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
theorem intValue?_two_complex : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem intValue?_neg_one_real : intValue? (-1 : ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)
theorem intValue?_neg_one_complex : intValue? (-1 : ℂ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

theorem EllipticRoot.real (E : Ext ℝ) :
    EllipticRoot (Interp.real.withExt E) (PowerExt.realWith E) where
  sq _ h := Real.sq_sqrt h.2
  pos d hd := ⟨⟨intValue?_two_real, le_of_lt hd⟩, ne_of_gt hd⟩
  mul d u hd h := ⟨⟨intValue?_two_real, nonneg_of_mul_nonneg_right h.2 hd⟩, Real.sqrt_mul (le_of_lt hd) u⟩
  zero h := by
    obtain ⟨x, hx, hx0⟩ := (h.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and
      self_mem_nhdsWithin |>.exists
    exact absurd hx.2 (not_le.2 hx0)
  root_sq u h _ := by
    change √u = (u ^ (4⁻¹ : ℝ)) ^ 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h.2]
    norm_num
  quarter u h _ := by
    change √√u = u ^ (4⁻¹ : ℝ)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h.2]
    norm_num
  quarter_inv u h _ := by
    change √(√u)⁻¹ = (u ^ (4⁻¹ : ℝ))⁻¹
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h.2]
    norm_num
  of_quarter u n hn h := by
    rcases h with h | ⟨-, k, hk⟩
    · exact ⟨intValue?_two_real, h.le⟩
    · exfalso
      have : (n : ℝ) = (4 * k : ℤ) := by push_cast; linarith
      have : n = 4 * k := by exact_mod_cast this
      omega
  not_quarter n k hn h := by
    have h := (intValue?_eq _ _).1 h
    have : (n : ℝ) = (4 * k : ℤ) := by push_cast; linarith
    have : n = 4 * k := by exact_mod_cast this
    omega
  defined u p h h0 := Or.inl (lt_of_le_of_ne h.2 (Ne.symm h0))
  two_ne := two_ne_zero
  one_pos := zero_lt_one
  root_one := Real.sqrt_one
  neg_pos _ h := _root_.neg_pos.2 h

theorem EllipticCalc.real (E : Ext ℝ) : EllipticCalc (Interp.real.withExt E) Heads.realEllipticF
    Heads.realEllipticE Heads.RealEllipticDomain Heads.RealEllipticEDomain := by
  have hpi := Real.pi_pos
  have hcos : ∀ θ : ℝ, 1 - 2 * Real.sin (2⁻¹ * θ) ^ 2 = Real.cos θ := fun θ => by
    have := Real.cos_two_mul (2⁻¹ * θ)
    rw [show 2 * (2⁻¹ * θ) = θ by ring] at this
    linear_combination -this - 2 * Real.sin_sq_add_cos_sq (2⁻¹ * θ)
  have hlt : ∀ y : ℝ, (Interp.real.withExt E).rootDefined (1 - y ^ 2) 2 → 1 - y ^ 2 ≠ 0 →
      0 < 1 - y ^ 2 ∧ -1 < y ∧ y < 1 := fun y h h0 => by
    have h1 : 0 < 1 - y ^ 2 := lt_of_le_of_ne h.2 (Ne.symm h0)
    exact ⟨h1, by nlinarith, by nlinarith⟩
  refine
  { derivF := fun φ m h => Heads.hasDerivAt_realEllipticF h
    derivE := fun φ m _ => Heads.hasDerivAt_realEllipticE φ m
    toE := fun φ m h => Or.inr h
    sin := Real.hasDerivAt_sin
    cos := Real.hasDerivAt_cos
    sq := Real.sin_sq_add_cos_sq
    sin_sub := fun u => ?_
    sin_add := fun u => ?_
    sin_arcsin := fun y h => Real.sin_arcsin h.1 h.2
    half_arcsin := fun y h => (hcos _).trans (Real.cos_arcsin y)
    half_arctan := fun y _ _ => (hcos _).trans ((Real.cos_arctan y).trans (one_div _))
    arctan := fun y _ _ => ⟨trivial, Real.hasDerivAt_arctan' y⟩
    arcsin := fun y h h0 => ?_
    arccos := fun y h h0 => ?_
    dom_arcsin := fun y m h h0 h1 h2 => ?_
    dom_half_arcsin := fun y h h0 => ?_
    dom_half_arctan := fun y h h0 => ?_ }
  · change Real.sin u = 1 - 2 * Real.sin (2⁻¹ * (u - Real.pi * 2⁻¹)) ^ 2
    rw [hcos, ← div_eq_mul_inv, Real.cos_sub_pi_div_two]
  · change Real.sin u = -1 + 2 * Real.sin (2⁻¹ * (u + Real.pi * 2⁻¹)) ^ 2
    have := hcos (u + Real.pi * 2⁻¹)
    rw [← div_eq_mul_inv, Real.cos_add_pi_div_two, div_eq_mul_inv] at this
    linear_combination this
  · obtain ⟨-, h1, h2⟩ := hlt y h h0
    refine ⟨⟨h1.le, h2.le⟩, ?_⟩
    have := Real.hasDerivAt_arcsin (x := y) h1.ne' h2.ne
    rwa [one_div] at this
  · obtain ⟨-, h1, h2⟩ := hlt y h h0
    refine ⟨⟨h1.le, h2.le⟩, ?_, Real.cos_arccos h1.le h2.le⟩
    have := Real.hasDerivAt_arccos (x := y) h1.ne' h2.ne
    rwa [one_div] at this
  · obtain ⟨-, h3, h4⟩ := hlt y h h0
    refine Heads.realEllipticDomain_of_abs_le (Real.neg_pi_div_two_le_arcsin y)
      (Real.arcsin_le_pi_div_two y) ?_
    change 0 < 1 - m * Real.sin (Real.arcsin y) ^ 2
    rw [Real.sin_arcsin h3.le h4.le]
    exact lt_of_le_of_ne h1.2 (Ne.symm h2)
  · obtain ⟨h1, h3, h4⟩ := hlt y h h0
    have := Real.neg_pi_div_two_le_arcsin y
    have := Real.arcsin_le_pi_div_two y
    refine Heads.realEllipticDomain_of_abs_le (φ := 2⁻¹ * Real.arcsin y) (by linarith)
      (by linarith) ?_
    rw [hcos, Real.cos_arcsin]
    exact Real.sqrt_pos.2 h1
  · have := Real.neg_pi_div_two_lt_arctan y
    have := Real.arctan_lt_pi_div_two y
    refine Heads.realEllipticDomain_of_abs_le (φ := 2⁻¹ * Real.arctan y) (by linarith)
      (by linarith) ?_
    rw [hcos]
    exact Real.cos_arctan_pos y

theorem fullF_real {E : Ext ℝ} {m : ℝ} (hm : m < 1) :
    FullF (Interp.real.withExt E) Heads.RealEllipticDomain m := fun φ _ _ =>
  Heads.realEllipticDomain_of_lt_one hm φ

theorem fullE_real {E : Ext ℝ} {m : ℝ} (hm : m ≤ 1) :
    FullE (Interp.real.withExt E) Heads.RealEllipticEDomain m := fun _ _ => Or.inl hm

/-! ### Over ℂ -/

private theorem complex_pos {d : ℂ} {E : Ext ℂ} (h : (Interp.complex.withExt E).lt 0 d) :
    ∃ r : ℝ, 0 < r ∧ d = r :=
  ⟨d.re, by simpa using h.2.2, Complex.ext (by simp) (by simpa using h.2.1)⟩

private theorem rootDefined_ne {E : Ext ℂ} {u : ℂ}
    (h : (Interp.complex.withExt E).rootDefined u 2) (h0 : u ≠ 0) : u ∈ Complex.slitPlane :=
  h.2.resolve_right h0

private theorem sqrt_pos_re {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (FnC.sqrt z).re := by
  have h0 := Complex.slitPlane_ne_zero hz
  rw [FnC.sqrt, Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 hz).1
  have : (Complex.log z * 2⁻¹).im = Complex.arg z / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
    ring
  rw [this]
  constructor <;> linarith

private theorem sqrt_sq (z : ℂ) : FnC.sqrt z ^ 2 = z := by simp [FnC.sqrt]

/-- A number with positive real part is the square root of its square. -/
private theorem sqrt_eq {z w : ℂ} (hw : 0 < w.re) (h : w ^ 2 = z) : FnC.sqrt z = w := by
  rw [← h]; exact Complex.sq_cpow_two_inv hw

theorem EllipticRoot.complex (E : Ext ℂ) :
    EllipticRoot (Interp.complex.withExt E) (PowerExt.complexWith E) := by
  have h4 : ∀ u : ℂ, u ≠ 0 → (u ^ (4⁻¹ : ℂ)) ^ 2 = FnC.sqrt u := fun u hu => by
    rw [FnC.sqrt, ← Complex.cpow_nat_mul]
    norm_num
  have hre : ∀ u : ℂ, u ∈ Complex.slitPlane → 0 < (u ^ (4⁻¹ : ℂ)).re := fun u hu => by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu), Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h1 := Complex.neg_pi_lt_arg u
    have h2 := Complex.arg_le_pi u
    have : (Complex.log u * 4⁻¹).im = Complex.arg u / 4 := by
      rw [show (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal,
        Complex.log_im]
      ring
    rw [this]
    constructor <;> linarith [Real.pi_pos]
  refine ⟨fun u _ => sqrt_sq u, fun d hd => ?_, fun d u hd h => ?_, fun h => ?_,
    fun u _ h0 => (h4 u h0).symm, fun u h h0 => ?_,
    fun u h h0 => ?_, fun u n hn h => ?_, fun n k hn h => ?_,
    fun u p h h0 => Or.inl (rootDefined_ne h h0), two_ne_zero, ?_, ?_,
    fun c hc => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := complex_pos hd
    exact ⟨⟨intValue?_two_complex, Or.inl (Complex.ofReal_mem_slitPlane.2 hr)⟩, by exact_mod_cast hr.ne'⟩
  · obtain ⟨r, hr, rfl⟩ := complex_pos hd
    rcases eq_or_ne u 0 with rfl | hu
    · refine ⟨⟨intValue?_two_complex, Or.inr rfl⟩, ?_⟩
      change FnC.sqrt _ = FnC.sqrt _ * FnC.sqrt _
      simp [FnC.sqrt]
    · have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hs := rootDefined_ne h (mul_ne_zero hrc hu)
      refine ⟨⟨intValue?_two_complex, Or.inl ?_⟩, ?_⟩
      · rw [Complex.mem_slitPlane_iff] at hs ⊢
        simpa [hr, hr.ne'] using hs
      · change (_ : ℂ) ^ _ = _ ^ _ * _ ^ _
        rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrc hu), Complex.cpow_def_of_ne_zero hrc,
          Complex.cpow_def_of_ne_zero hu, Complex.log_ofReal_mul hr hu, ← Complex.exp_add,
          Complex.ofReal_log hr.le]
        ring_nf
  · have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 0) (𝓝 0) := by
      have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨x, hx, hx0⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
    have hx0 : x < 0 := hx0
    have := rootDefined_ne hx (by exact_mod_cast hx0.ne)
    rw [Complex.ofReal_mem_slitPlane] at this
    exact absurd this (not_lt.2 hx0.le)
  · exact sqrt_eq (hre u (rootDefined_ne h h0)) (h4 u h0)
  · refine sqrt_eq ?_ ?_
    · have := hre u (rootDefined_ne h h0)
      rw [Complex.inv_re]
      exact div_pos this (Complex.normSq_pos.2 fun h => by
        change u ^ (4⁻¹ : ℂ) = 0 at h
        rw [h] at this; exact lt_irrefl _ this)
    · rw [inv_pow]
      exact congrArg _ (h4 u h0)
  · rcases h with h | ⟨-, k, hk⟩
    · exact ⟨intValue?_two_complex, Or.inl h⟩
    · exfalso
      have : (n : ℂ) = (4 * k : ℤ) := by push_cast; linear_combination 4 * hk
      have : n = 4 * k := by exact_mod_cast this
      omega
  · have h := (intValue?_eq _ _).1 h
    have : (n : ℂ) = (4 * k : ℤ) := by push_cast; linear_combination 4 * h
    have : n = 4 * k := by exact_mod_cast this
    omega
  · simp [Interp.withExt, Interp.complex]
  · simp [Interp.withExt, Interp.complex, FnC.sqrt]
  · obtain ⟨h1, h2, h3⟩ := hc
    exact ⟨h2, by simpa using h1, by simpa using h3⟩

private theorem arcsin_re {y : ℂ} (h : 1 - y ^ 2 ∈ Complex.slitPlane) :
    |(FnC.arcsin y).re| < Real.pi / 2 := by
  have hc : Complex.cos (FnC.arcsin y) = FnC.sqrt (1 - y ^ 2) :=
    InvValues.complex.cos_arcsin y h
  have hp := sqrt_pos_re h
  rw [← hc, Complex.cos_eq] at hp
  have he : (Complex.cos (FnC.arcsin y).re * Complex.cosh (FnC.arcsin y).im -
      Complex.sin (FnC.arcsin y).re * Complex.sinh (FnC.arcsin y).im * Complex.I).re =
      Real.cos (FnC.arcsin y).re * Real.cosh (FnC.arcsin y).im := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp [Complex.mul_re, Complex.cos_ofReal_re]
  rw [he] at hp
  have hcos := pos_of_mul_pos_left hp (Real.cosh_pos _).le
  have hr : (FnC.arcsin y).re = Complex.arg (Complex.I * y + FnC.sqrt (1 - y ^ 2)) := by
    rw [FnC.arcsin, ← Complex.log_im, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  have h1 := Complex.neg_pi_lt_arg (Complex.I * y + FnC.sqrt (1 - y ^ 2))
  have h2 := Complex.arg_le_pi (Complex.I * y + FnC.sqrt (1 - y ^ 2))
  rw [← hr] at h1 h2
  by_contra hc
  have hc := not_lt.1 hc
  have : Real.cos |(FnC.arcsin y).re| ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hc
    (by linarith [abs_le.2 ⟨h1.le, h2⟩, Real.pi_pos])
  rw [Real.cos_abs] at this
  linarith

private theorem arctan_facts {y : ℂ} (h : 1 + y ^ 2 ∈ Complex.slitPlane) :
    (y.re ≠ 0 ∨ (-1 < y.im ∧ y.im < 1)) ∧
      Complex.cos (Complex.arctan y) = (FnC.sqrt (1 + y ^ 2))⁻¹ := by
  have hd : y.re ≠ 0 ∨ (-1 < y.im ∧ y.im < 1) := by
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have he : 1 + y ^ 2 = ((1 - y.im ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im y, h1]
      push_cast; linear_combination (y.im : ℂ) ^ 2 * Complex.I_sq
    rw [he, Complex.ofReal_mem_slitPlane] at h
    have h3 : -1 < y.im := by nlinarith
    have := h2 h3
    nlinarith
  refine ⟨hd, ?_⟩
  have h0 := Complex.slitPlane_ne_zero h
  have hI : y ≠ Complex.I := by rintro rfl; simp at h0
  have hI' : y ≠ -Complex.I := by rintro rfl; simp at h0
  have hs := (OSR.arctan_log_mem_slitPlane_iff y).2 hd
  have hre : (Complex.arctan y).re = Complex.arg ((1 + y * Complex.I) / (1 - y * Complex.I)) / 2 := by
    rw [Complex.arctan, ← Complex.log_im]
    simp; ring
  have h1 := Complex.neg_pi_lt_arg ((1 + y * Complex.I) / (1 - y * Complex.I))
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hs).1
  have hc : 0 < (Complex.cos (Complex.arctan y)).re :=
    cos_re_pos (Real.cos_pos_of_mem_Ioo ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩)
  have hc0 : Complex.cos (Complex.arctan y) ≠ 0 := fun h => by simp [h] at hc
  have ht := Complex.tan_arctan hI hI'
  rw [Complex.tan_eq_sin_div_cos, div_eq_iff hc0] at ht
  rw [sqrt_eq (w := (Complex.cos (Complex.arctan y))⁻¹) ?_ ?_, inv_inv]
  · rw [Complex.inv_re]
    exact div_pos hc (Complex.normSq_pos.2 hc0)
  · rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination Complex.sin_sq_add_cos_sq (Complex.arctan y) -
      (Complex.sin (Complex.arctan y) + y * Complex.cos (Complex.arctan y)) * ht

theorem EllipticCalc.complex (E : Ext ℂ) : EllipticCalc (Interp.complex.withExt E)
    Heads.complexEllipticF Heads.complexEllipticE Heads.ComplexEllipticFDomain
    Heads.ComplexEllipticEDomain := by
  have hcos : ∀ θ : ℂ, 1 - 2 * Complex.sin (2⁻¹ * θ) ^ 2 = Complex.cos θ := fun θ => by
    have := Complex.cos_two_mul (2⁻¹ * θ)
    rw [show 2 * (2⁻¹ * θ) = θ by ring] at this
    linear_combination -this - 2 * Complex.sin_sq_add_cos_sq (2⁻¹ * θ)
  refine
  { derivF := fun φ m h => Heads.hasDerivAt_complexEllipticF h
    derivE := fun φ m h => Heads.hasDerivAt_complexEllipticE h
    toE := fun φ m h => h.1
    sin := Complex.hasDerivAt_sin
    cos := Complex.hasDerivAt_cos
    sq := Complex.sin_sq_add_cos_sq
    sin_sub := fun u => ?_
    sin_add := fun u => ?_
    sin_arcsin := InvValues.complex.sin_arcsin
    half_arcsin := fun y h => (hcos _).trans (InvValues.complex.cos_arcsin y h)
    half_arctan := fun y h h0 => (hcos _).trans (arctan_facts (rootDefined_ne h h0)).2
    arctan := fun y h h0 => ⟨?_, ?_⟩
    arcsin := fun y h h0 => ⟨rootDefined_ne h h0, InvCalc.complex.arcsin y (rootDefined_ne h h0) h0⟩
    arccos := fun y h h0 => ⟨rootDefined_ne h h0,
      InvCalc.complex.arccos y (rootDefined_ne h h0) h0,
      InvValues.complex.cos_arccos y (rootDefined_ne h h0)⟩
    dom_arcsin := fun y m h h0 h1 h2 => ⟨?_, fun _ => arcsin_re (rootDefined_ne h h0)⟩
    dom_half_arcsin := fun y h h0 => ⟨?_, fun h => by norm_num at h⟩
    dom_half_arctan := fun y h h0 => ⟨?_, fun h => by norm_num at h⟩ }
  · change Complex.sin u = 1 - 2 * Complex.sin (2⁻¹ * (u - Real.pi * 2⁻¹)) ^ 2
    rw [hcos, ← div_eq_mul_inv, Complex.cos_sub_pi_div_two]
  · change Complex.sin u = -1 + 2 * Complex.sin (2⁻¹ * (u + Real.pi * 2⁻¹)) ^ 2
    have := hcos (u + Real.pi * 2⁻¹)
    rw [← div_eq_mul_inv, Complex.cos_add_pi_div_two, div_eq_mul_inv] at this
    linear_combination this
  · constructor <;> rintro rfl <;> simp at h0
  · have := (OSR.hasStrictDerivAt_complexArctan
      (arctan_facts (rootDefined_ne h h0)).1).hasDerivAt
    rwa [one_div] at this
  · have : Complex.sin (FnC.arcsin y) = y :=
      InvValues.complex.sin_arcsin y (rootDefined_ne h h0)
    change 1 - m * Complex.sin (FnC.arcsin y) ^ 2 ∈ _
    rw [this]
    exact rootDefined_ne h1 h2
  · change 1 - 2 * Complex.sin (2⁻¹ * FnC.arcsin y) ^ 2 ∈ _
    rw [hcos, show Complex.cos (FnC.arcsin y) = _ from
      InvValues.complex.cos_arcsin y (rootDefined_ne h h0)]
    exact Or.inl (sqrt_pos_re (rootDefined_ne h h0))
  · have hs := rootDefined_ne h h0
    change 1 - 2 * Complex.sin (2⁻¹ * Complex.arctan y) ^ 2 ∈ _
    rw [hcos, (arctan_facts hs).2]
    refine Or.inl ?_
    rw [Complex.inv_re]
    have := sqrt_pos_re hs
    exact div_pos this (Complex.normSq_pos.2 fun h => by simp [h] at this)

theorem fullF_complex {E : Ext ℂ} {m : ℂ} (hm : m ≠ 1) :
    FullF (Interp.complex.withExt E) Heads.ComplexEllipticFDomain m := fun _ h h0 =>
  ⟨rootDefined_ne h h0, fun h => absurd h hm⟩

theorem fullE_complex {E : Ext ℂ} (m : ℂ) :
    FullE (Interp.complex.withExt E) Heads.ComplexEllipticEDomain m := by
  intro φ h
  refine rootDefined_ne (E := E) h.self_of_nhds fun h0 => ?_
  have R := EllipticRoot.complex E
  have h0 : 1 - m * Complex.sin φ ^ 2 = 0 := h0
  by_cases hc : Complex.cos φ = 0
  · -- `m = 1`: the radicand is `cos²`, which takes negative values near its zeros
    have hs : Complex.sin φ ^ 2 = 1 := by
      linear_combination Complex.sin_sq_add_cos_sq φ - Complex.cos φ * hc
    have hm : m = 1 := by rw [hs] at h0; linear_combination -h0
    have hs0 : -Complex.sin φ ≠ 0 := fun h => by
      rw [neg_eq_zero] at h; rw [h] at hs; norm_num at hs
    have hmap := (Complex.hasStrictDerivAt_cos φ).map_nhds_eq hs0
    rw [hc] at hmap
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), (Interp.complex.withExt E).rootDefined (z ^ 2) 2 := by
      rw [← hmap]
      refine h.mono fun z hz => ?_
      have : 1 - m * Complex.sin z ^ 2 = Complex.cos z ^ 2 := by
        rw [hm]; linear_combination -Complex.sin_sq_add_cos_sq z
      change (Interp.complex.withExt E).rootDefined (Complex.cos z ^ 2) 2
      rw [← this]
      exact hz
    have ht : Tendsto (fun x : ℝ => (x : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => (x : ℂ) * Complex.I) (𝓝 0) (𝓝 ((0 : ℝ) * Complex.I)) :=
        (by fun_prop : Continuous fun x : ℝ => (x : ℂ) * Complex.I).tendsto 0
      rw [Complex.ofReal_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨x, hx, hx0⟩ := ((ht.eventually h2).and self_mem_nhdsWithin).exists
    have hx0 : 0 < x := hx0
    have he : ((x : ℂ) * Complex.I) ^ 2 = ((-x ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination (x : ℂ) ^ 2 * Complex.I_sq
    rw [he] at hx
    have hxs := rootDefined_ne hx (by exact_mod_cast (by nlinarith : -x ^ 2 ≠ 0))
    rw [Complex.ofReal_mem_slitPlane] at hxs
    nlinarith
  · have hm : m ≠ 0 := by rintro rfl; simp at h0
    have hs : Complex.sin φ ≠ 0 := fun h => by simp [h] at h0
    refine R.radicand_ne (f := fun z => 1 - m * Complex.sin z ^ 2)
      ((((Complex.hasStrictDerivAt_sin φ).pow 2).const_mul m).const_sub 1) ?_ h h0
    simp [hm, hs, hc]

/-! ### The heads -/

/-- `I` reads `EllipticF[φ, m]` as `F φ m`, defined where `DF φ m`. -/
structure ReadsF (I : Interp 𝕜) (F : 𝕜 → 𝕜 → 𝕜) (DF : 𝕜 → 𝕜 → Prop) : Prop where
  val : ∀ φ m, I.ext.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = F φ m
  dom : ∀ φ m, I.ext.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ DF φ m

/-- `I` reads `EllipticE[φ, m]` as `E φ m`, defined where `DE φ m`. -/
structure ReadsE (I : Interp 𝕜) (E : 𝕜 → 𝕜 → 𝕜) (DE : 𝕜 → 𝕜 → Prop) : Prop where
  val : ∀ φ m, I.ext.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = E φ m
  dom : ∀ φ m, I.ext.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ DE φ m

theorem ReadsF.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.ellipticF]) :
    ReadsF (Interp.real.withExt E) Heads.realEllipticF Heads.RealEllipticDomain := by
  have h := hE Heads.ellipticF (by simp) _ rfl
  simp only [Ext.Gives, Heads.ellipticF] at h
  exact ⟨fun φ m => (h [φ, m]).1, fun φ m => (h [φ, m]).2⟩

theorem ReadsF.complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.ellipticF]) :
    ReadsF (Interp.complex.withExt E) Heads.complexEllipticF Heads.ComplexEllipticFDomain := by
  have h := hE Heads.ellipticF (by simp) _ rfl
  simp only [Ext.Gives, Heads.ellipticF] at h
  exact ⟨fun φ m => (h [φ, m]).1, fun φ m => (h [φ, m]).2⟩

theorem ReadsE.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.ellipticE]) :
    ReadsE (Interp.real.withExt E) Heads.realEllipticE Heads.RealEllipticEDomain := by
  have h := hE Heads.ellipticE (by simp) _ rfl
  simp only [Ext.Gives, Heads.ellipticE] at h
  exact ⟨fun φ m => (h [φ, m]).1, fun φ m => (h [φ, m]).2⟩

theorem ReadsE.complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.ellipticE]) :
    ReadsE (Interp.complex.withExt E) Heads.complexEllipticE Heads.ComplexEllipticEDomain := by
  have h := hE Heads.ellipticE (by simp) _ rfl
  simp only [Ext.Gives, Heads.ellipticE] at h
  exact ⟨fun φ m => (h [φ, m]).1, fun φ m => (h [φ, m]).2⟩

theorem ellipticF_supported_real : Supported HeadSem.real [Heads.ellipticF] := by
  simp [Supported, Heads.ellipticF]

theorem ellipticF_supported_complex : Supported HeadSem.complex [Heads.ellipticF] := by
  simp [Supported, Heads.ellipticF]

theorem ellipticE_supported_real : Supported HeadSem.real [Heads.ellipticE] := by
  simp [Supported, Heads.ellipticE]

theorem ellipticE_supported_complex : Supported HeadSem.complex [Heads.ellipticE] := by
  simp [Supported, Heads.ellipticE]

end OSR.Toolkit
