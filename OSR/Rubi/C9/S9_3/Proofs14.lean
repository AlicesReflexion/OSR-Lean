module

public import OSR.Rubi.C9.S9_3.Stated4
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `y' y^m` and `y'/y` for an unknown function `y` -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_near (L : Laws I P) (rd : ReadsDerivative I) :
    AntiderivHoldsUnderF I P "x" rule7.conditions rule7.body rule7.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  rw [rule7] at hc hF ⊢
  read_powers at hc hF ⊢
  have k := (rd.near (f := "y") (hF.mono fun v hv => ⟨hv.2.1, hv.1.2⟩)).self_of_nhds
  have m1 : env "m" + 1 ≠ 0 := fun h => hc.1 (by linear_combination h)
  have p := (L.pow_succ_exponent hF.self_of_nhds.2.2).1
  refine ⟨_, _, ((L.deriv_pow k (.inr p)).const_mul (env "q")).mul_const (env "m" + 1)⁻¹, ?_,
    hF.mono fun v hv => ⟨⟨⟨hv.2.1, (L.pow_succ_exponent hv.2.2).1⟩, m1⟩, rfl⟩⟩
  rw [show env "m" + 1 + -1 = env "m" by ring]
  field_simp

/-- The derivative of `y^(m+1) z^(m+1)` from the derivative of `y z`, where `y` and `z` satisfy `C m y`. -/
def PowerOfProduct (P : PowerExt I) (C : 𝕜 → (𝕜 → 𝕜) → 𝕜 → Prop) : Prop :=
  ∀ (y z : 𝕜 → 𝕜) (d m t : 𝕜), C m y t → HasDerivAt (fun v => y v * z v) d t →
    (∀ᶠ v in 𝓝 t, P.powDefined (y v) m ∧ P.powDefined (z v) m) →
    HasDerivAt (fun v => P.pow (y v) (m + 1) * P.pow (z v) (m + 1)) ((m + 1) * P.pow (y t) m * P.pow (z t) m * d) t

/-- If the powers of a product are the products of the powers. -/
theorem powerOfProduct_of_mul (L : Laws I P) {y z : 𝕜 → 𝕜} {d m t : 𝕜} (hd : HasDerivAt (fun v => y v * z v) d t)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined (y v) m ∧ P.powDefined (z v) m)
    (hm : ∀ u w, P.powDefined u m → P.powDefined w m → P.powDefined (u * w) m ∧ P.pow (u * w) m = P.pow u m * P.pow w m) :
    HasDerivAt (fun v => P.pow (y v) (m + 1) * P.pow (z v) (m + 1)) ((m + 1) * P.pow (y t) m * P.pow (z t) m * d) t := by
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  obtain ⟨p1, p2⟩ := hm _ _ h1 h2
  refine ((L.deriv_pow (p := m + 1) hd (.inr (L.pow_succ_exponent p1).1)).congr_deriv ?_).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)
  · rw [show m + 1 + -1 = m by ring, p2]
    ring
  · obtain ⟨q1, q2⟩ := hm _ _ hv.1 hv.2
    simp only [(L.pow_succ_exponent q1).2, (L.pow_succ_exponent hv.1).2, (L.pow_succ_exponent hv.2).2, q2]
    ring

theorem mul_powers_int (L : Laws I P) {m : 𝕜} (hm : ∃ k : ℤ, m = k) (u w : 𝕜) (h1 : P.powDefined u m)
    (h2 : P.powDefined w m) : P.powDefined (u * w) m ∧ P.pow (u * w) m = P.pow u m * P.pow w m := by
  obtain ⟨k, rfl⟩ := hm
  exact ⟨L.pow.int_defined _ k (mul_ne_zero (L.pow.ne_zero _ _ h1) (L.pow.ne_zero _ _ h2)), by
    rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]⟩

theorem powerOfProduct_real (E : Ext ℝ) :
    PowerOfProduct (I := Interp.real.withExt E) (PowerExt.realWith E) fun _ _ _ => True := by
  intro y z d m t _ hd h
  refine powerOfProduct_of_mul (Laws.realWith E) hd h fun u w h1 h2 => ?_
  by_cases hm : ∃ k : ℤ, m = k
  · exact mul_powers_int (Laws.realWith E) hm u w h1 h2
  · replace h1 : 0 < u := h1.resolve_right fun h => hm h.2
    replace h2 : 0 < w := h2.resolve_right fun h => hm h.2
    exact ⟨.inl (mul_pos h1 h2), Real.mul_rpow h1.le h2.le⟩

/-- Over ℂ, for an integer `m` or a differentiable `y`. -/
theorem powerOfProduct_complex (E : Ext ℂ) : PowerOfProduct (I := Interp.complex.withExt E) (PowerExt.complexWith E)
    fun m y t => (∃ k : ℤ, m = k) ∨ DifferentiableAt ℂ y t := by
  intro y z d m t hC hd h
  have L := Laws.complexWith E
  rcases hC with hm | hy
  · exact powerOfProduct_of_mul L hd h (mul_powers_int L hm)
  · have h0 : ∀ᶠ v in 𝓝 t, y v ≠ 0 := h.mono fun v hv => L.pow.ne_zero _ _ hv.1
    obtain ⟨h1, h2⟩ := h.self_of_nhds
    have y0 := h0.self_of_nhds
    have z0 := L.pow.ne_zero _ _ h2
    have hz : HasDerivAt z (d * (y t)⁻¹ + y t * z t * (-deriv y t / y t ^ 2)) t :=
      (hd.fun_mul (hy.hasDerivAt.fun_inv y0)).congr_of_eventuallyEq (h0.mono fun v hv => by field_simp)
    refine ((L.deriv_pow hy.hasDerivAt (.inr (L.pow_succ_exponent h1).1)).fun_mul
      (L.deriv_pow hz (.inr (L.pow_succ_exponent h2).1))).congr_deriv ?_
    rw [show m + 1 + -1 = m by ring, (L.pow_succ_exponent h1).2, (L.pow_succ_exponent h2).2]
    field_simp
    ring

theorem rule8_core (L : Laws I P) (rd : ReadsDerivative I) {C : 𝕜 → (𝕜 → 𝕜) → 𝕜 → Prop} (hP : PowerOfProduct P C)
    {cs : List Cond} (hC : ∀ env, Conds I P env cs → env "m" ≠ -1 ∧ ∀ t,
      (∀ᶠ v in 𝓝 t, I.ext.fnDefined "y" [v]) → C (env "m") (fun v => I.ext.fn "y" [v]) t) :
    AntiderivHoldsUnderF I P "x" cs rule8.body rule8.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  rw [rule8] at hF ⊢
  read_powers at hF ⊢
  obtain ⟨m0, hc⟩ := hC env hc
  have m1 : env "m" + 1 ≠ 0 := fun h => m0 (by linear_combination h)
  have hz : ∀ v, P.powDefined (I.ext.fn "z" [v]) (env "n" + -1 * env "m") → P.powDefined (I.ext.fn "z" [v]) (env "n") →
      P.powDefined (I.ext.fn "z" [v]) (env "m") ∧ P.pow (I.ext.fn "z" [v]) (env "n") =
        P.pow (I.ext.fn "z" [v]) (env "n" + -1 * env "m") * P.pow (I.ext.fn "z" [v]) (env "m") := fun v h1 h2 => by
    have h3 := (L.alg.combo L.pow 1 (-1) 0 (env "m") h2 h1 (by push_cast; ring)).1
    have h4 := (L.alg.add _ _ _ h1 h3).2
    rw [show env "n" + -1 * env "m" + env "m" = env "n" by ring] at h4
    exact ⟨h3, h4⟩
  have hd : HasDerivAt (fun v => I.ext.fn "y" [v] * I.ext.fn "z" [v]) (I.ext.bind ⟨"calculus1", "diff"⟩
      [fun v => I.ext.fn "y" [v] * I.ext.fn "z" [v]] [t]) t := by
    rw [rd.val]
    exact ((rd.dom _ _).1 hF.self_of_nhds.1.1.1.2).2.hasDerivAt
  have hp := hF.mono fun v hv => (⟨hv.1.2.2, (hz v hv.1.1.2.1.2 hv.2.2).1⟩ :
    P.powDefined (I.ext.fn "y" [v]) (env "m") ∧ P.powDefined (I.ext.fn "z" [v]) (env "m"))
  refine ⟨_, _, ((hP _ _ _ _ _ (hc t (hF.mono fun v hv => hv.1.2.1)) hd hp).const_mul (env "q")).mul_const
    (env "m" + 1)⁻¹, ?_, (hF.and hp).mono fun v ⟨hv, h1, h2⟩ => ⟨⟨⟨⟨hv.1.2.1, (L.pow_succ_exponent h1).1⟩, hv.2.1,
      (L.pow_succ_exponent h2).1⟩, m1⟩, by ring⟩⟩
  obtain ⟨⟨⟨-, ⟨-, a1⟩, a2⟩, -⟩, -, a3⟩ := hF.self_of_nhds
  rw [(hz t a1 a3).2]
  generalize P.pow (I.ext.fn "z" [t]) (env "n" + -1 * env "m") = W at *
  field_simp

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.derivative], fun E hE =>
    rule8_core (.realWith E) (readsDerivative_real (by simp [rule8.heads]) hE) (powerOfProduct_real E) fun env hc => by
      rw [rule8] at hc
      read_powers at hc
      exact ⟨hc.1, fun _ _ => trivial⟩⟩

/-- `rule8` over ℂ. RUBI's rule only needs the derivative of `y z`. If `y` jumps, the result can jump although `y z`
does not: for `y = z = i` at some points and `y = z = -i` at the others, `y z = -1` and the integrand is 0, but
`y^(3/2) z^(3/2)` is `-i` or `i`. So `y` has to be differentiable, unless `m` is an integer. -/
def rule8_differentiable : CRule := {rule8 with
  id := rule8.id ++ "_differentiable"
  conditions := rule8.conditions ++
    [.or (.int (.var "m")) (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [.fn "y" (.args [.var "x"])]) (.args []))]}

noncomputable def rule8_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

theorem rule8_differentiable_v2fractional_complex :
    CRule.HoldsFX rule8_differentiable.heads rule8_differentiable .complex :=
  ⟨by simp [Supported, rule8_differentiable.heads, Heads.derivative, Heads.differentiable], fun E hE =>
    rule8_core (.complexWith E) (readsDerivative_complex (by simp [rule8_differentiable.heads]) hE)
      (powerOfProduct_complex E) fun env hc => by
      have rv := readsDifferentiable_complex (by simp [rule8_differentiable.heads]) hE
      simp only [rule8_differentiable, rule8, List.cons_append, List.nil_append] at hc
      read_powers at hc
      exact ⟨hc.1, fun t ht => hc.2.2.imp id fun h => (rv _).1 h.2 t ht⟩⟩

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads, Heads.derivative], fun E hE =>
    rule7_near (.realWith E) (readsDerivative_real (by simp [rule7.heads]) hE)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.derivative], fun E hE =>
    rule7_near (.complexWith E) (readsDerivative_complex (by simp [rule7.heads]) hE)⟩

end

end OSR.Rubi.S9_3
