module

public import OSR.Rubi.C3.S3_2_2.Stated
public import OSR.Rubi.C3.S3_2_2.Stated4
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.EllipticPiFactor

@[expose] public section
noncomputable section
namespace OSR.Rubi.S3_2_2
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0, 3.2.2 #5: where `F` has a value, `(u/v) ^ m` must have one too, for `u = a + b x` and
`v = c + d x`. -/
theorem rule5_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {cs : List Cond} {F : Expr} (hcs : ∀ c ∈ rule5.conditions, c ∈ cs)
    (hF : ∀ env : String → 𝕜, evalF I P env F = evalF I P env rule5.body)
    (hy : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ v : 𝕜,
      DefinedF I P (Function.update env "x" v) F → DefinedF I P (Function.update env "x" v) rule5.body ∧
        P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m")) :
    AntiderivSubstHoldsF I P rule5.x cs F rule5.result rule5.integrals rule5.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hy := hy env hc
  replace hc := fun c h => (L.cond env c).1 (hc c (hcs c h))
  simp only [hF]
  suffices H : ∃ κ y : 𝕜 → 𝕜, ∀ v : 𝕜, P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m") →
      DefinedF I P (Function.update env "x" v) rule5.body → _ from
    let ⟨κ, y, h⟩ := H; ⟨κ, y, fun v hv => h v (hy v hv).2 (hy v hv).1⟩
  simp [rule5, Dom, val, CondVal] at hc
  simp only [rule5, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨h0, hq, hr, hm, hb, hd⟩ := hc
  refine ⟨fun v => env "d" ^ 2 * P.pow (env "g" * (env "a" + env "b" * v) * (env "b")⁻¹) (env "m") *
      ((P.pow ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m"))⁻¹ *
        ((P.pow (env "i" * (env "c" + env "d" * v) * (env "d")⁻¹) (env "m"))⁻¹ *
          ((env "b" * env "c" + -(env "a" * env "d"))⁻¹ * (env "i" ^ 2)⁻¹))),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v hY h1 h2 hv hn hl hp => ?_⟩
  rw [(linear_multiple v hb hq).trans (mul_right_comm _ _ _)] at h1 ⊢
  rw [(linear_multiple v hd hr).trans (mul_right_comm _ _ _)] at h2 ⊢
  obtain ⟨h3, h4⟩ := pow_of_add_two K L.alg hm h2
  have hi := left_ne_zero_of_mul (left_ne_zero_of_mul (K.ne_zero _ _ h3))
  have p3 := L.alg.ne_zero _ _ h3
  have p1 := L.alg.ne_zero _ _ hY
  refine ⟨deriv_ratio_weight K L.alg _ h1 h3 hY, ⟨hv, rfl⟩, fun E hE hx => ?_, ⟨hY, ⟨hn, hl⟩, hp⟩, _,
    strict_ratio _ _ hv, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp only [hE, hx, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨⟨hb, h1⟩, ⟨⟨hd, h3⟩, hv, hY⟩, ⟨⟨hi, h0⟩, p3⟩, p1⟩
  · rw [h4]
    dsimp only
    generalize P.pow (env "A" + _) (env "p") = T
    generalize P.pow (env "i" * _ * _) (env "m") = X at p3 ⊢
    generalize P.pow (_ * (env "c" + env "d" * v)⁻¹) (env "m") = Y at p1 ⊢
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    field_simp

theorem rule5_v2fractional_complex : rule5.HoldsFX rule5.heads .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => ⟨cutThin_of_moves (by decide), rule5_subst (Laws.complexWith E)
    (fun _ h => h) (fun env => evalF_cutAway _ _) fun env _ v h => by
      obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
      refine ⟨h1, .inl ?_⟩
      simpa [evalF, (PowerCalc.complexWith E).pow_neg_one] using (h2 _ (List.mem_singleton_self _)).2⟩⟩

/-- Rubi 4.17.3.0, 3.2.2 #6: where `F` has a value, `(u/v) ^ m` must have one too, for `u = a + b x` and
`v = c + d x`. -/
theorem rule6_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {cs : List Cond} {F : Expr} (hcs : ∀ c ∈ rule6.conditions, c ∈ cs)
    (hF : ∀ env : String → 𝕜, evalF I P env F = evalF I P env rule6.body)
    (hy : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ v : 𝕜,
      DefinedF I P (Function.update env "x" v) F → DefinedF I P (Function.update env "x" v) rule6.body ∧
        P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m")) :
    AntiderivSubstHoldsF I P rule6.x cs F rule6.result rule6.integrals rule6.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hy := hy env hc
  replace hc := fun c h => (L.cond env c).1 (hc c (hcs c h))
  simp only [hF]
  suffices H : ∃ κ y : 𝕜 → 𝕜, ∀ v : 𝕜, P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m") →
      DefinedF I P (Function.update env "x" v) rule6.body → _ from
    let ⟨κ, y, h⟩ := H; ⟨κ, y, fun v hv => h v (hy v hv).2 (hy v hv).1⟩
  simp [rule6, Dom, val, CondVal] at hc
  simp only [rule6, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, h0, hq, hr, hm, hb, hd⟩ := hc
  simp only [int_ratio K hn hs]
  refine ⟨fun v => env "d" ^ 2 * P.pow (env "g" * (env "a" + env "b" * v) * (env "b")⁻¹) (env "m") *
      ((P.pow ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m"))⁻¹ *
        ((P.pow (env "i" * (env "c" + env "d" * v) * (env "d")⁻¹) (env "m"))⁻¹ *
          ((env "b" * env "c" + -(env "a" * env "d"))⁻¹ * (env "i" ^ 2)⁻¹))),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v hY h1 h2 hu₁ hv₁ hl hp => ?_⟩
  have hv := K.ne_zero _ _ hv₁
  have hn := hn ▸ K.int_defined _ j (mul_ne_zero (K.ne_zero _ _ hu₁) (inv_ne_zero hv))
  rw [(linear_multiple v hb hq).trans (mul_right_comm _ _ _)] at h1 ⊢
  rw [(linear_multiple v hd hr).trans (mul_right_comm _ _ _)] at h2 ⊢
  obtain ⟨h3, h4⟩ := pow_of_add_two K L.alg hm h2
  have hi := left_ne_zero_of_mul (left_ne_zero_of_mul (K.ne_zero _ _ h3))
  have p3 := L.alg.ne_zero _ _ h3
  have p1 := L.alg.ne_zero _ _ hY
  refine ⟨deriv_ratio_weight K L.alg _ h1 h3 hY, ⟨hv, rfl⟩, fun E hE hx => ?_, ⟨hY, ⟨hn, hl⟩, hp⟩, _,
    strict_ratio _ _ hv, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp only [hE, hx, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨⟨hb, h1⟩, ⟨⟨hd, h3⟩, hv, hY⟩, ⟨⟨hi, h0⟩, p3⟩, p1⟩
  · rw [h4]
    dsimp only
    generalize P.pow (env "A" + _) (env "p") = T
    generalize P.pow (env "i" * _ * _) (env "m") = X at p3 ⊢
    generalize P.pow (_ * (env "c" + env "d" * v)⁻¹) (env "m") = Y at p1 ⊢
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    field_simp

theorem rule6_v2fractional_complex : rule6.HoldsFX rule6.heads .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [rule6, CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_neg_one] at hcs hF ⊢
      have hv := hF.2.1.1.2.mono fun v h => (PowerCalc.complexWith E).ne_zero _ _ h
      exact ⟨hv.mono fun _ h => .inl h, (Varies.var t).ratio hcs.2.2.1 hv⟩, rule6_subst (Laws.complexWith E)
    (fun _ h => h) (fun env => evalF_cutAway _ _) fun env _ v h => by
      obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
      refine ⟨h1, .inl ?_⟩
      simpa [evalF, (PowerCalc.complexWith E).pow_neg_one] using (h2 _ (List.mem_singleton_self _)).2⟩⟩

/-- `(u/v) ^ m` has a value over ℝ, for `f + g x = g u/b` and `h + i x = i v/d` with powers `m` and `-2 - m`. -/
theorem ratio_powDefined (E : Ext ℝ) {a b c d f g h i m q v : ℝ} (hq : b * f + -(a * g) = 0)
    (hr : d * h + -(c * i) = 0) (hm : m + q + 2 = 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hc : (∃ n, (Interp.real.withExt E).toInt? m = some n) ∨ (Interp.real.withExt E).lt 0 (b * d * g * i))
    (h1 : (PowerExt.realWith E).powDefined (f + g * v) m)
    (h2 : (PowerExt.realWith E).powDefined (h + i * v) q) :
    (PowerExt.realWith E).powDefined ((a + b * v) * (c + d * v)⁻¹) m := by
  have K := PowerCalc.realWith E
  have h3 := K.ne_zero _ _ h1
  have h4 := K.ne_zero _ _ h2
  rw [linear_multiple v hb hq] at h3
  rw [linear_multiple v hd hr] at h4
  have hy := mul_ne_zero (right_ne_zero_of_mul h3) (inv_ne_zero (right_ne_zero_of_mul h4))
  have int (n : ℤ) (hn : m = n) : (PowerExt.realWith E).powDefined ((a + b * v) * (c + d * v)⁻¹) m :=
    hn ▸ K.int_defined _ n hy
  rcases h1 with h1 | ⟨-, n, hn⟩
  · rcases h2 with h2 | ⟨-, n, hn⟩
    · rcases hc with ⟨n, hn⟩ | hc
      · exact int n ((intValue?_eq _ _).1 hn)
      · refine .inl ?_
        have h5 : (a + b * v) * (c + d * v)⁻¹ * (b * d * g * i) =
            (b * d * (c + d * v)⁻¹) ^ 2 * ((f + g * v) * (h + i * v)) := by
          have h6 := right_ne_zero_of_mul h4
          rw [linear_multiple v hb hq, linear_multiple v hd hr]
          field_simp
        have h7 : 0 < (b * d * (c + d * v)⁻¹) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hb hd) (inv_ne_zero (right_ne_zero_of_mul h4)))
        exact pos_of_mul_pos_left (h5 ▸ mul_pos h7 (mul_pos h1 h2)) (le_of_lt hc)
    · exact int (-n - 2) (by push_cast; linear_combination hm - hn)
  · exact int n hn

/-- Over ℝ, `(u/v) ^ m` has a value for `m ∈ ℤ` or `b d g i > 0`. -/
theorem rule5_nondegenerate_v2fractional_real : rule5_nondegenerate.HoldsFX rule5_nondegenerate.heads .real :=
  ⟨by simp [Supported, rule5_nondegenerate.heads], fun E _ => rule5_subst (Laws.realWith E)
    (fun _ h => List.mem_append_left _ h) (fun _ => rfl) fun env hc v h => ⟨h, by
      have K := PowerCalc.realWith E
      simp [rule5_nondegenerate, rule5, CondF, DefinedF, evalF, K.pow_neg_one] at hc h
      obtain ⟨-, hq, hr, hm, hb, hd, hc⟩ := hc
      exact ratio_powDefined E hq hr hm hb hd hc h.1.1 h.1.2⟩⟩

/-- Over ℝ, `(u/v) ^ m` has a value for `m ∈ ℤ` or `b d g i > 0`. -/
theorem rule6_nondegenerate_v2fractional_real : rule6_nondegenerate.HoldsFX rule6_nondegenerate.heads .real :=
  ⟨by simp [Supported, rule6_nondegenerate.heads], fun E _ => rule6_subst (Laws.realWith E)
    (fun _ h => List.mem_append_left _ h) (fun _ => rfl) fun env hc v h => ⟨h, by
      have K := PowerCalc.realWith E
      simp [rule6_nondegenerate, rule6, CondF, DefinedF, evalF, K.pow_neg_one] at hc h
      obtain ⟨-, -, -, hq, hr, hm, hb, hd, hc⟩ := hc
      exact ratio_powDefined E hq hr hm hb hd hc h.1.1 h.1.2⟩⟩

end OSR.Rubi.S3_2_2
