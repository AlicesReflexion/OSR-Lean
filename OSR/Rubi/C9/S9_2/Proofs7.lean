module

public import OSR.Rubi.C9.S9_2.Stated
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.Hypergeometric2F1Range
public import OSR.Toolkit.PiecewiseLinearIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: powers of two piecewise linear functions and `Hypergeometric2F1`

With `a = u'`, `b = v'`, and the locally constant `K = b u - a v`, the argument of `Hypergeometric2F1` in RUBI's
results is `z = -a v / K`, and `1 - z = b u / K`. Over ℝ the results have a value where `b u / K > 0`. On every
interval on which the integrand has a value, `b u / K` has one sign. Each rule has two real variants: one for
`b u / K > 0`, with RUBI's result, and one for the other sign, so together they cover all of ℝ. -/

namespace OSR.Rubi.S9_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.Hyp2F1Calc Filter Topology

/-- `b u / (b u - a v)`, for `a = u'` and `b = v'`. -/
def ratio : Expr := (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"]))) (.fn "v" (.args [.var "x"])))) (.int (-1))))

/-- `a v / (a v - b u)`, for `a = u'` and `b = v'`. -/
def ratioExchanged : Expr := (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"]))) (.fn "u" (.args [.var "x"])))) (.int (-1))))

/-- `rule8` where `b u / (b u - a v)` is positive. -/
def rule8_positive : CRule := {rule8 with
  id := rule8.id ++ "_positive_ratio"
  conditions := rule8.conditions ++ [.pred ⟨"osr1", "above"⟩ "x" (.args [ratio, .int 0]) (.args [])]
  offCutComplex := []}

/-- `rule8` where `b u / (b u - a v)` is negative: there `b u / (a v)` is positive. -/
def rule8_negative : CRule := {rule8 with
  id := rule8.id ++ "_negative_ratio"
  result := .app2 .mul (.app2 .mul (.pow (.fn "v" (.args [.var "x"])) (.var "n")) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.var "n")) (.int (-1))))
    (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [.int 1, .app2 .mul (.int (-1)) (.var "n"),
      .app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.int 1),
      .app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"]))) (.fn "v" (.args [.var "x"]))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))) (.int (-1)))]))
  conditions := rule8.conditions.take 2 ++ [.or (.nint (.var "n")) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.int 0)),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"]))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))) (.int (-1)))), .int 0]) (.args [])]
  offCutComplex := []}

/-- `rule17` where `b u / (b u - a v)` is positive. -/
def rule17_positive : CRule := {rule17 with
  id := rule17.id ++ "_positive_ratio"
  conditions := rule17.conditions ++ [.pred ⟨"osr1", "above"⟩ "x" (.args [ratio, .int 0]) (.args [])]
  offCutComplex := []}

/-- `rule17` with `u` and `v` exchanged, where `b u / (b u - a v)` is negative: there `a v / (a v - b u)` is
positive. -/
def rule17_negative : CRule := {rule17 with
  id := rule17.id ++ "_negative_ratio"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "u" (.args [(.var "x")])))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "n")), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "u" (.args [(.var "x")])))) (.int (-1))))])))
  conditions := rule17.conditions.take 2 ++ [.or (.nint (.var "m")) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"])))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [ratioExchanged, .int 0]) (.args [])]
  offCutComplex := []}

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- `v^(n + 1)` times the function. -/
theorem power_mul_hypergeometric (L : Laws I P) (H : Hyp2F1Calc I P F Off) {v : 𝕜 → 𝕜} {b c e n p q t : 𝕜}
    (hn : ¬NonposInt (n + 1)) (hc : c = n + 2) (hp : p = -q) (hv : HasDerivAt v b t) (pv : P.powDefined (v t) n)
    (ho : Off (e * v t)) :
    HasDerivAt (fun y => P.pow (v y) (n + 1) * F q (n + 1) c (e * v y))
      ((n + 1) * b * P.pow (v t) n * P.pow (1 - e * v t) p) t := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv
  have h := H.mul_left (y := fun y => P.pow (v y) (n + 1)) (z := fun y => e * v y) (ρ := b * (v t)⁻¹) hn
    (by rw [hc]; ring : c = n + 1 + 1) hp ho
    ((L.deriv_pow hv (.inr v1)).congr_deriv (by
      rw [show n + 1 + -1 = n by ring, v3]
      field_simp))
    ((hv.const_mul e).congr_deriv (by field_simp))
  refine h.congr_deriv ?_
  simp only [v3]
  field_simp

/-- `u^m / (k u)^m` is locally constant. -/
theorem power_ratio (L : Laws I P) {u : 𝕜 → 𝕜} {a k m t : 𝕜} (hu : HasDerivAt u a t)
    (pu : P.powDefined (u t) m) (pq : P.powDefined (k * u t) m) :
    HasDerivAt (fun y => P.pow (u y) m * (P.pow (k * u y) m)⁻¹) 0 t := by
  obtain ⟨u0, -, -, -, u4⟩ := L.pow_shift pu
  obtain ⟨k0, -, -, -, k4⟩ := L.pow_shift pq
  have hk : k ≠ 0 := left_ne_zero_of_mul k0
  have z := L.alg.ne_zero _ _ pq
  refine ((L.deriv_pow hu (.inr pu)).fun_mul ((L.deriv_pow (hu.const_mul k) (.inr pq)).fun_inv z)).congr_deriv ?_
  rw [u4, k4]
  field_simp
  ring

/-- The derivative of the result of `rule17`. -/
theorem two_powers (L : Laws I P) (H : Hyp2F1Calc I P F Off) {u v : 𝕜 → 𝕜} {a b K m n t : 𝕜} (hb : b ≠ 0)
    (hk : K ≠ 0) (eK : K = b * u t + -1 * a * v t) (hn : ¬NonposInt (n + 1)) (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b t) (pu : P.powDefined (u t) m) (pv : P.powDefined (v t) n)
    (pq : P.powDefined (b * u t * K⁻¹) m) (ho : Off (-1 * a * v t * K⁻¹)) :
    HasDerivAt (fun y => P.pow (u y) m * P.pow (v y) (n + 1) * (b * (n + 1) * P.pow (b * u y * K⁻¹) m)⁻¹ *
      F (-1 * m) (n + 1) (n + 2) (-1 * a * v y * K⁻¹)) (P.pow (u t) m * P.pow (v t) n) t := by
  have e1 : ∀ y, b * u y * K⁻¹ = b * K⁻¹ * u y := fun y => by ring
  have e2 : ∀ y, -1 * a * v y * K⁻¹ = -1 * a * K⁻¹ * v y := fun y => by ring
  simp only [e1, e2] at pq ho ⊢
  have h1 := power_mul_hypergeometric L H (q := -1 * m) (p := m) hn rfl (by ring) hv pv ho
  have h2 := power_ratio L hu pu pq
  have n0 : n + 1 ≠ 0 := ne_zero_of_not_nonposInt hn
  have z := L.alg.ne_zero _ _ pq
  have e3 : 1 - -1 * a * K⁻¹ * v t = b * K⁻¹ * u t := by
    field_simp
    linear_combination eK
  rw [e3] at h1
  refine (((h2.fun_mul h1).const_mul (b * (n + 1))⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun y => ?_)
  · generalize P.pow (b * K⁻¹ * u t) m = Z at *
    field_simp
    ring
  · simp only [mul_inv]
    ring

/-- The derivative of the result of `rule8`. -/
theorem power_over (L : Laws I P) (H : Hyp2F1Calc I P F Off) {u v : 𝕜 → 𝕜} {a b K n t : 𝕜} (hb : b ≠ 0)
    (hk : K ≠ 0) (eK : K = b * u t + -1 * a * v t) (hn : ¬NonposInt (n + 1)) (h0 : u t ≠ 0)
    (hv : HasDerivAt v b t) (pv : P.powDefined (v t) n) (ho : Off (-1 * a * v t * K⁻¹)) :
    HasDerivAt (fun y => P.pow (v y) (n + 1) * ((n + 1) * K)⁻¹ *
      F 1 (n + 1) (n + 2) (-1 * a * v y * K⁻¹)) (P.pow (v t) n * (u t)⁻¹) t := by
  have e2 : ∀ y, -1 * a * v y * K⁻¹ = -1 * a * K⁻¹ * v y := fun y => by ring
  simp only [e2] at ho ⊢
  have h1 := power_mul_hypergeometric L H (q := 1) (p := -1) hn rfl rfl hv pv ho
  have n0 : n + 1 ≠ 0 := ne_zero_of_not_nonposInt hn
  have e3 : 1 - -1 * a * K⁻¹ * v t = b * K⁻¹ * u t := by
    field_simp
    linear_combination eK
  rw [e3, L.pow.pow_neg_one] at h1
  refine ((h1.const_mul ((n + 1) * K)⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
  · field_simp
  · ring

/-- The derivative of the result of `rule8_negative`. -/
theorem power_over_inverse (L : Laws I P) (H : Hyp2F1Calc I P F Off) {u v : 𝕜 → 𝕜} {a b K n t : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) (eK : K = b * u t + -1 * a * v t) (hn : ¬NonposInt (-1 * n)) (h0 : u t ≠ 0)
    (hv : HasDerivAt v b t) (pv : P.powDefined (v t) n) (ho : Off (-1 * K * (a * v t)⁻¹)) :
    HasDerivAt (fun y => P.pow (v y) n * (a * n)⁻¹ *
      F 1 (-1 * n) (-1 * n + 1) (-1 * K * (a * v y)⁻¹)) (P.pow (v t) n * (u t)⁻¹) t := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv
  have n0 : n ≠ 0 := fun h => ne_zero_of_not_nonposInt hn (by rw [h]; ring)
  have h := H.mul_left (a := 1) (y := fun y => P.pow (v y) n) (z := fun y => -1 * K * (a * v y)⁻¹)
    (ρ := -1 * b * (v t)⁻¹) (p := -1) hn rfl rfl ho
    ((L.deriv_pow hv (.inr pv)).congr_deriv (by rw [v4]; ring))
    ((((hv.const_mul a).fun_inv (mul_ne_zero ha v0)).const_mul (-1 * K)).congr_deriv (by field_simp))
  have e3 : 1 - -1 * K * (a * v t)⁻¹ = b * u t * (a * v t)⁻¹ := by
    field_simp
    linear_combination eK
  rw [e3, L.pow.pow_neg_one] at h
  refine ((h.const_mul (a * n)⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
  · field_simp
  · ring

theorem not_nonposInt_of_cond (H : Hyp2F1Calc I P F Off) {n : 𝕜}
    (h : (¬∃ k : ℤ, n = k) ∨ I.lt 0 (n + 1)) : ¬NonposInt (n + 1) :=
  h.elim (fun h => not_nonposInt.2 fun m hm => h ⟨-m - 1, by push_cast; linear_combination hm⟩) (H.pos _)

theorem not_nonposInt_of_cond_neg (H : Hyp2F1Calc I P F Off) {n : 𝕜}
    (h : (¬∃ k : ℤ, n = k) ∨ I.lt 0 (-1 * n)) : ¬NonposInt (-1 * n) :=
  h.elim (fun h => not_nonposInt.2 fun m hm => h ⟨m, by push_cast; linear_combination -hm⟩) (H.pos _)

theorem rule17_near (L : Laws I P) (H : Hyp2F1Calc I P F Off) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I)
    {env : String → 𝕜} {t : 𝕜} (hc : Conds I P env rule17.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule17.body)
    (hq : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) (env "m") ∧
      Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule17.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule17.result)
        (evalF I P (Function.update env "x" t) rule17.body) t := by
  rw [rule17] at hc hF ⊢
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.1.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.2.1)
  have hK := PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have hn := not_nonposInt_of_cond H (n := env "n") hc.2.2.1
  have n0 := ne_zero_of_not_nonposInt hn
  replace hq : ∀ᶠ y in 𝓝 t, P.powDefined (b * I.ext.fn "u" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) (env "m") ∧ Off (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    refine ⟨hy.1, ?_⟩
    convert hy.2 using 1
    linear_combination (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.antideriv_at (two_powers L H hb hk rfl hn d1 d2 h0.1.2 h0.2.2 hq.self_of_nhds.1 hq.self_of_nhds.2) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.2.2).2.1
  have p2 : ¬b * (env "n" + 1) * P.pow (b * I.ext.fn "u" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) (env "m") = 0 :=
    mul_ne_zero (mul_ne_zero hb n0) (L.alg.ne_zero _ _ hy0.1)
  have p3 := (H.dom (-1 * env "m") (env "n" + 1) (env "n" + 2) (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0.2⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hy.1.2, hy0.1, hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rule17_positive_near (L : Laws I P) (H : Hyp2F1Calc I P F Off) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I)
    {env : String → 𝕜} {t : 𝕜} (hc : Conds I P env rule17_positive.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule17_positive.body)
    (hB : I.ext.Gives Heads.above.sym Heads.aboveMeaning) (hr : ∀ r : ℝ, 0 < r → P.powDefined (r : 𝕜) (env "m") ∧ Off (1 - (r : 𝕜))) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule17_positive.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule17_positive.result)
        (evalF I P (Function.update env "x" t) rule17_positive.body) t := by
  simp only [rule17_positive, rule17, List.cons_append, List.nil_append, ratio] at hc hF ⊢
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.1.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.2.1)
  have hK := PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.1.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have hn := not_nonposInt_of_cond H (n := env "n") hc.2.2.1
  have n0 := ne_zero_of_not_nonposInt hn
  have hq : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) (env "m") ∧
      Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) := by
    filter_upwards [hF, hu, hv, hK] with y hy h1 h2 h3
    have hB := (hB _ _).1 hc.2.2.2.2.2 y ?_ trivial
    · simp only [toInt?_neg_one, zpow_neg_one, zero_add] at hB
      obtain ⟨r, r0, hB⟩ := hB
      rw [hB]
      exact hr r r0
    · simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const, h1.2.1, h2.2.1,
        h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, h3, hk, not_false_eq_true, and_self]
  replace hq : ∀ᶠ y in 𝓝 t, P.powDefined (b * I.ext.fn "u" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) (env "m") ∧ Off (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    refine ⟨hy.1, ?_⟩
    convert hy.2 using 1
    linear_combination (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.antideriv_at (two_powers L H hb hk rfl hn d1 d2 h0.1.2 h0.2.2 hq.self_of_nhds.1 hq.self_of_nhds.2) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.2.2).2.1
  have p2 : ¬b * (env "n" + 1) * P.pow (b * I.ext.fn "u" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) (env "m") = 0 :=
    mul_ne_zero (mul_ne_zero hb n0) (L.alg.ne_zero _ _ hy0.1)
  have p3 := (H.dom (-1 * env "m") (env "n" + 1) (env "n" + 2) (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0.2⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hy.1.2, hy0.1, hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rule17_negative_near (L : Laws I P) (H : Hyp2F1Calc I P F Off) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I)
    {env : String → 𝕜} {t : 𝕜} (hc : Conds I P env rule17_negative.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule17_negative.body)
    (hB : I.ext.Gives Heads.above.sym Heads.aboveMeaning) (hr : ∀ r : ℝ, 0 < r → P.powDefined (r : 𝕜) (env "n") ∧ Off (1 - (r : 𝕜))) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule17_negative.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule17_negative.result)
        (evalF I P (Function.update env "x" t) rule17_negative.body) t := by
  simp only [rule17_negative, rule17, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, ratioExchanged] at hc hF ⊢
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.1.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.2.1)
  have hK := PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t]) ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.1.2 t ⟨g1.2, g2.1⟩ ⟨g2.2, g1.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  replace hK := hK.mono fun y hy => (by linear_combination -hy :
    a * I.ext.fn "v" [y] + -1 * b * I.ext.fn "u" [y] = a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])
  have hn := not_nonposInt_of_cond H (n := env "m") hc.2.2.1
  have n0 := ne_zero_of_not_nonposInt hn
  have hq : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y])⁻¹) (env "n") ∧
      Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y])⁻¹) := by
    filter_upwards [hF, hu, hv, hK] with y hy h1 h2 h3
    have hB := (hB _ _).1 hc.2.2.2.2.2 y ?_ trivial
    · simp only [toInt?_neg_one, zpow_neg_one, zero_add] at hB
      obtain ⟨r, r0, hB⟩ := hB
      rw [hB]
      exact hr r r0
    · simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const, h1.2.1, h2.2.1,
        h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, h3, hk, not_false_eq_true, and_self]
  replace hq : ∀ᶠ y in 𝓝 t, P.powDefined (a * I.ext.fn "v" [y] * (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹) (env "n") ∧ Off (-1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    refine ⟨hy.1, ?_⟩
    convert hy.2 using 1
    linear_combination (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.antideriv_at (two_powers L H ha hk rfl hn d2 d1 h0.2.2 h0.1.2 hq.self_of_nhds.1 hq.self_of_nhds.2) (by read_rule; ring) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.1.2).2.1
  have p2 : ¬a * (env "m" + 1) * P.pow (a * I.ext.fn "v" [y] * (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹) (env "n") = 0 :=
    mul_ne_zero (mul_ne_zero ha n0) (L.alg.ne_zero _ _ hy0.1)
  have p3 := (H.dom (-1 * env "n") (env "m" + 1) (env "m" + 2) (-1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0.2⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hy.2.2, hy0.1, hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rule8_near (L : Laws I P) (H : Hyp2F1Calc I P F Off) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I)
    {env : String → 𝕜} {t : 𝕜} (hc : Conds I P env rule8.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule8.body)
    (hq : ∀ᶠ y in 𝓝 t, Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule8.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule8.result)
        (evalF I P (Function.update env "x" t) rule8.body) t := by
  rw [rule8] at hc hF ⊢
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.2.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.1.1)
  have hK := PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have hn := not_nonposInt_of_cond H (n := env "n") hc.2.2.1
  have n0 := ne_zero_of_not_nonposInt hn
  replace hq : ∀ᶠ y in 𝓝 t, Off (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    convert hy using 1
    linear_combination (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.antideriv_at (power_over (u := fun y => I.ext.fn "u" [y]) L H hb hk rfl hn h0.2.2 d2 h0.1.2 hq.self_of_nhds) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.1.2).2.1
  have p2 : ¬(env "n" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) = 0 := mul_ne_zero n0 hk
  have p3 := (H.dom 1 (env "n" + 1) (env "n" + 2) (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rule8_positive_near (L : Laws I P) (H : Hyp2F1Calc I P F Off) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ReadsApart I)
    {env : String → 𝕜} {t : 𝕜} (hc : Conds I P env rule8_positive.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule8_positive.body)
    (hB : I.ext.Gives Heads.above.sym Heads.aboveMeaning) (hr : ∀ r : ℝ, 0 < r → Off (1 - (r : 𝕜))) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule8_positive.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule8_positive.result)
        (evalF I P (Function.update env "x" t) rule8_positive.body) t := by
  simp only [rule8_positive, rule8, List.cons_append, List.nil_append, ratio] at hc hF ⊢
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.2.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.1.1)
  have hK := PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.1.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have hn := not_nonposInt_of_cond H (n := env "n") hc.2.2.1
  have n0 := ne_zero_of_not_nonposInt hn
  have hq : ∀ᶠ y in 𝓝 t, Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) := by
    filter_upwards [hF, hu, hv, hK] with y hy h1 h2 h3
    have hB := (hB _ _).1 hc.2.2.2.2.2 y ?_ trivial
    · simp only [toInt?_neg_one, zpow_neg_one, zero_add] at hB
      obtain ⟨r, r0, hB⟩ := hB
      rw [hB]
      exact hr r r0
    · simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const, h1.2.1, h2.2.1,
        h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, h3, hk, not_false_eq_true, and_self]
  replace hq : ∀ᶠ y in 𝓝 t, Off (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    convert hy using 1
    linear_combination (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.antideriv_at (power_over (u := fun y => I.ext.fn "u" [y]) L H hb hk rfl hn h0.2.2 d2 h0.1.2 hq.self_of_nhds) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.1.2).2.1
  have p2 : ¬(env "n" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) = 0 := mul_ne_zero n0 hk
  have p3 := (H.dom 1 (env "n" + 1) (env "n" + 2) (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rule8_negative_near (L : Laws I P) (H : Hyp2F1Calc I P F Off) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    {env : String → 𝕜} {t : 𝕜} (hc : Conds I P env rule8_negative.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule8_negative.body)
    (hB : I.ext.Gives Heads.above.sym Heads.aboveMeaning) (hr : ∀ r : ℝ, 0 < r → Off (1 - (r : 𝕜))) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule8_negative.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule8_negative.result)
        (evalF I P (Function.update env "x" t) rule8_negative.body) t := by
  simp only [rule8_negative, rule8, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero] at hc hF ⊢
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.2.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.1.1)
  have hK := PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hn := not_nonposInt_of_cond_neg H (n := env "n") hc.2.2.1
  have n0 : env "n" ≠ 0 := fun h => ne_zero_of_not_nonposInt hn (by rw [h]; ring)
  have v0 : ∀ᶠ y in 𝓝 t, I.ext.fn "v" [y] ≠ 0 := hF.mono fun y hy => (L.pow_shift hy.1.2).1
  have hq : ∀ᶠ y in 𝓝 t, Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) := by
    filter_upwards [hF, hu, hv] with y hy h1 h2 
    have hB := (hB _ _).1 hc.2.2.2.2 y ?_ trivial
    · simp only [toInt?_neg_one, zpow_neg_one, zero_add] at hB
      obtain ⟨r, r0, hB⟩ := hB
      rw [hB]
      exact hr r r0
    · simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const, h1.2.1, h2.2.1,
        h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, mul_ne_zero ha (L.pow_shift hy.1.2).1, not_false_eq_true, and_self]
  replace hq : ∀ᶠ y in 𝓝 t, Off (-1 * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * (a * I.ext.fn "v" [y])⁻¹) := by
    filter_upwards [hq, hu, hv, hK, v0] with y hy hy1 hy2 hy3 v0
    simp only [hy1.2.1, hy2.2.1] at hy
    convert hy using 1
    linear_combination (a * I.ext.fn "v" [y])⁻¹ * hy3 + mul_inv_cancel₀ (mul_ne_zero ha v0)
  refine L.antideriv_at (power_over_inverse (u := fun y => I.ext.fn "u" [y]) L H ha hb rfl hn h0.2.2 d2 h0.1.2 hq.self_of_nhds) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK, v0] with y hy hy0 hy1 hy2 hy3 v0
  have p1 : ¬a * env "n" = 0 := mul_ne_zero ha n0
  have p2 : ¬a * I.ext.fn "v" [y] = 0 := mul_ne_zero ha v0
  have p3 := (H.dom 1 (-1 * env "n") (-1 * env "n" + 1) (-1 * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * (a * I.ext.fn "v" [y])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hy.2.2, hy.1.2, p1, p2, p3, not_false_eq_true, and_self]

end

noncomputable def rule8_positive.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative,
    OSR.Heads.apart, OSR.Heads.piecewiseLinear, OSR.Heads.above]

theorem rule8_positive_v2fractional_real : CRule.HoldsFX rule8_positive.heads rule8_positive .real :=
  ⟨by simp [Supported, rule8_positive.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.apart, Heads.piecewiseLinear, Heads.above], fun E hE env hcs t hF =>
    rule8_positive_near (.realWith E) (.real (by simp [rule8_positive.heads]) hE) (readsDerivative_real (by simp [rule8_positive.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule8_positive.heads]) _ rfl) (readsApart_real (by simp [rule8_positive.heads]) hE)
      ((Laws.realWith E).conds hcs) (hF.mono fun v hv => ((Laws.realWith E).read _ _).2.1 hv)
      (hE Heads.above (by simp [rule8_positive.heads]) _ rfl) fun r r0 => (by change 1 - r < 1; linarith)⟩

noncomputable def rule8_negative.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative,
    OSR.Heads.apart, OSR.Heads.piecewiseLinear, OSR.Heads.above]

theorem rule8_negative_v2fractional_real : CRule.HoldsFX rule8_negative.heads rule8_negative .real :=
  ⟨by simp [Supported, rule8_negative.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.apart, Heads.piecewiseLinear, Heads.above], fun E hE env hcs t hF =>
    rule8_negative_near (.realWith E) (.real (by simp [rule8_negative.heads]) hE) (readsDerivative_real (by simp [rule8_negative.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule8_negative.heads]) _ rfl)
      ((Laws.realWith E).conds hcs) (hF.mono fun v hv => ((Laws.realWith E).read _ _).2.1 hv)
      (hE Heads.above (by simp [rule8_negative.heads]) _ rfl) fun r r0 => (by change 1 - r < 1; linarith)⟩

noncomputable def rule17_positive.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative,
    OSR.Heads.apart, OSR.Heads.piecewiseLinear, OSR.Heads.above]

theorem rule17_positive_v2fractional_real : CRule.HoldsFX rule17_positive.heads rule17_positive .real :=
  ⟨by simp [Supported, rule17_positive.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.apart, Heads.piecewiseLinear, Heads.above], fun E hE env hcs t hF =>
    rule17_positive_near (.realWith E) (.real (by simp [rule17_positive.heads]) hE) (readsDerivative_real (by simp [rule17_positive.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule17_positive.heads]) _ rfl) (readsApart_real (by simp [rule17_positive.heads]) hE)
      ((Laws.realWith E).conds hcs) (hF.mono fun v hv => ((Laws.realWith E).read _ _).2.1 hv)
      (hE Heads.above (by simp [rule17_positive.heads]) _ rfl) fun r r0 => ⟨.inl r0, by change 1 - r < 1; linarith⟩⟩

noncomputable def rule17_negative.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative,
    OSR.Heads.apart, OSR.Heads.piecewiseLinear, OSR.Heads.above]

theorem rule17_negative_v2fractional_real : CRule.HoldsFX rule17_negative.heads rule17_negative .real :=
  ⟨by simp [Supported, rule17_negative.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.apart, Heads.piecewiseLinear, Heads.above], fun E hE env hcs t hF =>
    rule17_negative_near (.realWith E) (.real (by simp [rule17_negative.heads]) hE) (readsDerivative_real (by simp [rule17_negative.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule17_negative.heads]) _ rfl) (readsApart_real (by simp [rule17_negative.heads]) hE)
      ((Laws.realWith E).conds hcs) (hF.mono fun v hv => ((Laws.realWith E).read _ _).2.1 hv)
      (hE Heads.above (by simp [rule17_negative.heads]) _ rfl) fun r r0 => ⟨.inl r0, by change 1 - r < 1; linarith⟩⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule8])
    (by simp [Supported, rule8.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.apart, Heads.piecewiseLinear])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => ?_) fun E hE env hcs t hF hC => ?_
  · have L := Laws.complexWith E
    have hc := L.conds hcs
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    have rd := readsDerivative_complex (by simp [rule8.heads]) hE
    have hP := hE Heads.piecewiseLinear (by simp [rule8.heads]) _ rfl
    have hA := readsApart_complex (by simp [rule8.heads]) hE
    simp only [rule8] at hc hF
    read_rule at hc hF
    obtain rfl := List.mem_singleton.1 he
    obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd hc.1.2
    replace hu := hu t (hF.mono fun y hy => hy.2.1)
    obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd hc.2.1.2
    replace hv := hv t (hF.mono fun y hy => hy.1.1)
    have hK := PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
    have hk : b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t] ≠ 0 := by
      obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
      obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
      have hk := hA _ _ hc.2.2.2.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
      simp only [e1, e2] at hk
      exact fun h => hk (by linear_combination h)
    refine ⟨?_, fun _ => b * a * (b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t])⁻¹, ?_⟩
    · filter_upwards [hu, hv, hK] with y h1 h2 h3
      refine (L.read _ _).2.2 ?_
      simp only [rule8]
      read_rule
      simp only [h1.2.1, h2.2.1, h3, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, hk,
        not_false_eq_true, and_self]
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hu, (hu.and (hv.and hK)).eventually_nhds] with y h1 h2
      refine ⟨((h1.1.const_mul b).mul_const _).congr_of_eventuallyEq ?_,
        mul_ne_zero (mul_ne_zero hb ha) (inv_ne_zero hk)⟩
      filter_upwards [h2] with w hw
      rw [(L.read _ _).1]
      simp only [rule8]
      read_rule
      simp only [hw.1.2.1, hw.2.1.2.1, hw.2.2]
  · have L := Laws.complexWith E
    refine rule8_near L (.complex (by simp [rule8.heads]) hE) (readsDerivative_complex (by simp [rule8.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule8.heads]) _ rfl) (readsApart_complex (by simp [rule8.heads]) hE)
      (L.conds hcs) (hF.mono fun v hv => (L.read _ _).2.1 hv) (hC.mono fun y hy => ?_)
    have h := hy _ (List.mem_singleton.2 rfl)
    rw [(L.read _ _).1] at h
    read_rule at h
    exact (by change 1 - (1 - _) ∈ _; rw [sub_sub_cancel]; exact h)

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule17])
    (by simp [Supported, rule17.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.apart, Heads.piecewiseLinear])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => ?_) fun E hE env hcs t hF hC => ?_
  · have L := Laws.complexWith E
    have hc := L.conds hcs
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    have rd := readsDerivative_complex (by simp [rule17.heads]) hE
    have hP := hE Heads.piecewiseLinear (by simp [rule17.heads]) _ rfl
    have hA := readsApart_complex (by simp [rule17.heads]) hE
    simp only [rule17] at hc hF
    read_rule at hc hF
    obtain rfl := List.mem_singleton.1 he
    obtain ⟨a, ha, hu⟩ := PiecewiseLinear.reads (f := "u") hP rd hc.1.2
    replace hu := hu t (hF.mono fun y hy => hy.1.1)
    obtain ⟨b, hb, hv⟩ := PiecewiseLinear.reads (f := "v") hP rd hc.2.1.2
    replace hv := hv t (hF.mono fun y hy => hy.2.1)
    have hK := PiecewiseLinear.apart (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
    have hk : b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t] ≠ 0 := by
      obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
      obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
      have hk := hA _ _ hc.2.2.2.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
      simp only [e1, e2] at hk
      exact fun h => hk (by linear_combination h)
    refine ⟨?_, fun _ => b * a * (b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t])⁻¹, ?_⟩
    · filter_upwards [hu, hv, hK] with y h1 h2 h3
      refine (L.read _ _).2.2 ?_
      simp only [rule17]
      read_rule
      simp only [h1.2.1, h2.2.1, h3, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, hk,
        not_false_eq_true, and_self]
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hu, (hu.and (hv.and hK)).eventually_nhds] with y h1 h2
      refine ⟨((h1.1.const_mul b).mul_const _).congr_of_eventuallyEq ?_,
        mul_ne_zero (mul_ne_zero hb ha) (inv_ne_zero hk)⟩
      filter_upwards [h2] with w hw
      rw [(L.read _ _).1]
      simp only [rule17]
      read_rule
      simp only [hw.1.2.1, hw.2.1.2.1, hw.2.2]
  · have L := Laws.complexWith E
    refine rule17_near L (.complex (by simp [rule17.heads]) hE) (readsDerivative_complex (by simp [rule17.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rule17.heads]) _ rfl) (readsApart_complex (by simp [rule17.heads]) hE)
      (L.conds hcs) (hF.mono fun v hv => (L.read _ _).2.1 hv) (hC.mono fun y hy => ?_)
    have h := hy _ (List.mem_singleton.2 rfl)
    rw [(L.read _ _).1] at h
    read_rule at h
    exact ⟨.inl h, by change 1 - (1 - _) ∈ _; rw [sub_sub_cancel]; exact h⟩

end

end OSR.Rubi.S9_2
