module

public import OSR.Rubi.C3.S3_3.Stated3
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.BranchCutPolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md)

`ln(a + b x) ln(c + d x)/x`, by a formula with seven logarithms and the polylogarithms of orders 2
and 3.
No relation between the
logarithms is needed for the derivative; each has to be off its branch cut. -/

namespace OSR.Rubi.S3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `Li₂(z(x))` at a point with `1 - z = w` off the cut of the logarithm. -/
theorem hasDerivAt_polyLog_two {Lis : ℂ → ℂ → ℂ} {E : Ext ℂ}
    (pl : PolyLogCalc (offLog E) Lis Heads.polyLogPlane) {z : ℂ → ℂ} {z' w t : ℂ}
    (hz : HasDerivAt z z' t) (h0 : z t ≠ 0) (hw : 1 - z t = w) (h : w ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Lis 2 (z v)) (-Complex.log w * (z' / z t)) t ∧
      HasDerivAt (fun v => Lis 3 (z v)) (Lis 2 (z t) * (z' / z t)) t := by
  have hD : z t ∈ Heads.polyLogPlane := by
    rw [show z t = 1 - w by rw [← hw]; ring]
    exact one_sub_mem_polyLogPlane (E := E) w h
  have h2 := (pl.deriv 2 _ hD h0).comp t hz
  have h3 := (pl.deriv 3 _ hD h0).comp t hz
  rw [show (2 : ℂ) - 1 = 1 by norm_num, pl.one _ hD, hw] at h2
  rw [show (3 : ℂ) - 1 = 2 by norm_num] at h3
  exact ⟨h2.congr_deriv (by simp only [offLog, Interp.withExt, Interp.complex]; ring),
      h3.congr_deriv (by ring)⟩

/-- The derivative of the formula, from those of its parts. -/
theorem hasDerivAt_three_logs {X A B Y R S T P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ : ℂ → ℂ} {t u β δ : ℂ}
    (hX : HasDerivAt X u t) (hY : HasDerivAt Y u t) (hA : HasDerivAt A β t) (hB : HasDerivAt B δ t)
    (hR : HasDerivAt R (δ - β) t) (hS : HasDerivAt S (u - δ) t) (hT : HasDerivAt T (-δ) t)
    (h₁ : HasDerivAt P₁ (-X t * β) t) (h₂ : HasDerivAt P₂ (-Y t * δ) t)
    (h₃ : HasDerivAt P₃ (-T t * (β - δ)) t) (h₄ : HasDerivAt P₄ (-S t * (β - δ)) t)
    (k₁ : HasDerivAt Q₁ (P₁ t * β) t) (k₂ : HasDerivAt Q₂ (P₂ t * δ) t)
    (k₃ : HasDerivAt Q₃ (P₃ t * (β - δ)) t) (k₄ : HasDerivAt Q₄ (P₄ t * (β - δ)) t) :
    HasDerivAt (fun v => X v * A v * B v + -(2⁻¹ * (X v + -Y v) * (A v + R v) ^ 2) +
      2⁻¹ * (X v + -S v + T v) * R v ^ 2 + (B v + -R v) * P₁ v + (A v + R v) * P₂ v +
      -(R v * P₃ v) + R v * P₄ v + -Q₁ v + -Q₂ v + -Q₃ v + Q₄ v) (A t * B t * u) t := by
  have H1 := (hX.fun_mul hA).fun_mul hB
  have H2 := (((hX.fun_add hY.fun_neg).const_mul 2⁻¹).fun_mul ((hA.fun_add hR).fun_pow 2)).fun_neg
  have H3 := (((hX.fun_add hS.fun_neg).fun_add hT).const_mul 2⁻¹).fun_mul (hR.fun_pow 2)
  have H4 := (hB.fun_add hR.fun_neg).fun_mul h₁
  have H5 := (hA.fun_add hR).fun_mul h₂
  have H6 := (hR.fun_mul h₃).fun_neg
  have H7 := (((H1.fun_add H2).fun_add H3).fun_add H4).fun_add H5
  have H8 := ((H7.fun_add H6).fun_add (hR.fun_mul h₄)).fun_add k₁.fun_neg
  have H9 := ((H8.fun_add k₂.fun_neg).fun_add k₃.fun_neg).fun_add k₄
  refine H9.congr_deriv ?_
  clear * -
  norm_num
  ring

/-- RUBI 3.3 #41, over ℂ off the branch cuts of the seven logarithms in the result. -/
theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex := by
  refine holdsFX_offCut_result (by decide) (by simp [Supported, rule51.heads, Heads.polyLog])
    (fun E _ => cutThin_of_varies fun env hcs t hF => ?_) fun E hE env hcs t hF hcut => ?_
  · have K := PowerCalc.complexWith E
    simp [rule51, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
    obtain ⟨hD, ha, hb, hc, hd⟩ := hcs
    obtain ⟨⟨hp, hq⟩, hx⟩ := hF
    have hp : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ≠ 0 := hp
    have hq : ∀ᶠ v in 𝓝 t, env "c" + env "d" * v ≠ 0 := hq
    have hD' : env "b" * env "c" - env "a" * env "d" ≠ 0 := by rwa [sub_eq_add_neg]
    have hcq : ∀ᶠ v in 𝓝 t, env "c" * env "a" + env "c" * env "b" * v ≠ 0 := hp.mono fun v h => by
      rw [show env "c" * env "a" + env "c" * env "b" * v = env "c" * (env "a" + env "b" * v)
          by ring]; exact mul_ne_zero hc h
    have hap : ∀ᶠ v in 𝓝 t, env "a" * env "c" + env "a" * env "d" * v ≠ 0 := hq.mono fun v h => by
      rw [show env "a" * env "c" + env "a" * env "d" * v = env "a" * (env "c" + env "d" * v)
          by ring]; exact mul_ne_zero ha h
    have hbp : ∀ᶠ v in 𝓝 t, env "b" * env "c" + env "b" * env "d" * v ≠ 0 := hq.mono fun v h => by
      rw [show env "b" * env "c" + env "b" * env "d" * v = env "b" * (env "c" + env "d" * v)
          by ring]; exact mul_ne_zero hb h
    intro e he
    simp only [rule51, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp [rule51, DefinedF, evalF, ha], ((Varies.var t).const_mul
        (mul_ne_zero (neg_ne_zero.2 hb) (inv_ne_zero ha))).congr fun v => ?_⟩
      simp [rule51, evalF, K.pow_neg_one]; ring
    · refine ⟨by simp [rule51, DefinedF, evalF], (((Varies.var t).const_mul hb).const_add
        (env "a")).congr fun v => ?_⟩
      simp [rule51, evalF]
    · refine ⟨by simp [rule51, DefinedF, evalF], (((Varies.var t).const_mul hd).const_add
        (env "c")).congr fun v => ?_⟩
      simp [rule51, evalF]
    · refine ⟨by simp [rule51, DefinedF, evalF, hc], ((Varies.var t).const_mul
        (mul_ne_zero (neg_ne_zero.2 hd) (inv_ne_zero hc))).congr fun v => ?_⟩
      simp [rule51, evalF, K.pow_neg_one]; ring
    · refine ⟨hp.mono fun v h => ?_, (Varies.moebius (a := env "a" * env "c") (b := env "a" *
        env "d") (c := env "c" * env "a")
        (d := env "c" * env "b") ?_ hcq).congr fun v => ?_⟩
      · simp [rule51, DefinedF, evalF, hc, h]
      · rw [show env "a" * env "d" * (env "c" * env "a") + -(env "a" * env "c" * (env "c" *
          env "b")) = -(env "a" * env "c" * (env "b" * env "c" - env "a" * env "d")) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero ha hc) hD')
      · rw [show env "c" * env "a" + env "c" * env "b" * v = env "c" * (env "a" + env "b" * v)
          by ring]
        simp [rule51, evalF, K.pow_neg_one]
        exact .inl (by ring)
    · refine ⟨hq.mono fun v h => ?_, (Varies.moebius (a := 0) (b := -(env "b" * env "c" - env "a" *
        env "d")) (c := env "a" * env "c")
        (d := env "a" * env "d") ?_ hap).congr fun v => ?_⟩
      · simp [rule51, DefinedF, evalF, ha, h]
      · rw [zero_mul, neg_zero, add_zero]
        exact mul_ne_zero (neg_ne_zero.2 hD') (mul_ne_zero ha hc)
      · rw [show env "a" * env "c" + env "a" * env "d" * v = env "a" * (env "c" + env "d" * v)
          by ring]
        simp [rule51, evalF, K.pow_neg_one]
        exact .inl (.inl (by ring))
    · refine ⟨hq.mono fun v h => ?_, (Varies.moebius (a := env "b" * env "c" - env "a" * env "d")
        (b := 0) (c := env "b" * env "c")
        (d := env "b" * env "d") ?_ hbp).congr fun v => ?_⟩
      · simp [rule51, DefinedF, evalF, hb, h]
      · rw [zero_mul, zero_add]
        exact neg_ne_zero.2 (mul_ne_zero hD' (mul_ne_zero hb hd))
      · rw [show env "b" * env "c" + env "b" * env "d" * v = env "b" * (env "c" + env "d" * v)
          by ring]
        simp [rule51, evalF, K.pow_neg_one]
        exact .inl (by ring)
  · have K := (Laws.offLog E).pow
    have hE : E.Admits HeadSem.complex rule51.heads := hE
    have pl := PolyLogCalc.offLog (hE.single (by simp [rule51.heads]))
    simp [rule51, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, K.pow_two,
        pl.head,
      pl.dom] at hcs hF hcut ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    obtain ⟨hD, ha, hb, hc, hd⟩ := hcs
    obtain ⟨cX, cA, cB, cY, cR, cS, cT⟩ := hcut
    have hp : ∀ᶠ x in 𝓝 t, a + b * x ≠ 0 := cA.mono fun _ h => Complex.slitPlane_ne_zero h
    have hq : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 := cB.mono fun _ h => Complex.slitPlane_ne_zero h
    have hz : ∀ {f g : ℂ → ℂ}, (∀ᶠ x in 𝓝 t, f x ∈ Complex.slitPlane) →
        (∀ᶠ x in 𝓝 t, 1 - g x = f x) → ∀ᶠ x in 𝓝 t, g x ∈ Heads.polyLogPlane :=
            fun {f g} h1 h2 => by
      filter_upwards [h1, h2] with x h1 h2
      rw [show g x = 1 - f x by linear_combination -h2]
      exact one_sub_mem_polyLogPlane (E := E) _ h1
    have e₁ : ∀ᶠ x in 𝓝 t, 1 - (1 + b * x * a⁻¹) = -(b * x * a⁻¹) := .of_forall fun x => by ring
    have e₂ : ∀ᶠ x in 𝓝 t, 1 - (1 + d * x * c⁻¹) = -(d * x * c⁻¹) := .of_forall fun x => by ring
    have e₃ : ∀ᶠ x in 𝓝 t, 1 - d * (a + b * x) * ((c + d * x)⁻¹ * b⁻¹) =
        (b * c + -(a * d)) * ((c + d * x)⁻¹ * b⁻¹) := hq.mono fun x h => by
      field_simp
      ring
    have e₄ : ∀ᶠ x in 𝓝 t, 1 - c * (a + b * x) * ((c + d * x)⁻¹ * a⁻¹) =
        (a * d + -(b * c)) * x * ((c + d * x)⁻¹ * a⁻¹) := hq.mono fun x h => by
      linear_combination -(a * a⁻¹) * mul_inv_cancel₀ h - mul_inv_cancel₀ ha
    have d₁ := hz cX e₁
    have d₂ := hz cY e₂
    have d₃ := hz cT e₃
    have d₄ := hz cS e₄
    have p0 := hp.self_of_nhds
    have q0 := hq.self_of_nhds
    have x0 : t ≠ 0 := fun h => Complex.slitPlane_ne_zero cX.self_of_nhds (by simp [h])
    have Dp : HasDerivAt (fun v => a + b * v) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add a
    have Dq : HasDerivAt (fun v => c + d * v) d t := by
      simpa using ((hasDerivAt_id' t).const_mul d).const_add c
    have Dx : ∀ k m : ℂ, HasDerivAt (fun v => k * v * m) (k * m) t := fun k m => by
      simpa using ((hasDerivAt_id' t).const_mul k).mul_const m
    have DX : HasDerivAt (fun v => Complex.log (-(b * v * a⁻¹))) t⁻¹ t :=
      ((Dx b a⁻¹).fun_neg.clog cX.self_of_nhds).congr_deriv (by field_simp)
    have DY : HasDerivAt (fun v => Complex.log (-(d * v * c⁻¹))) t⁻¹ t :=
      ((Dx d c⁻¹).fun_neg.clog cY.self_of_nhds).congr_deriv (by field_simp)
    have DA : HasDerivAt (fun v => Complex.log (a + b * v)) (b / (a + b * t)) t :=
      Dp.clog cA.self_of_nhds
    have DB : HasDerivAt (fun v => Complex.log (c + d * v)) (d / (c + d * t)) t :=
      Dq.clog cB.self_of_nhds
    have DR : HasDerivAt (fun v => Complex.log (a * (c + d * v) * ((a + b * v)⁻¹ * c⁻¹)))
        (d / (c + d * t) - b / (a + b * t)) t :=
      (((Dq.const_mul a).fun_mul ((Dp.fun_inv p0).mul_const c⁻¹)).clog cR.self_of_nhds).congr_deriv
        (by field_simp; ring)
    have DS : HasDerivAt (fun v => Complex.log ((a * d + -(b * c)) * v * ((c + d * v)⁻¹ * a⁻¹)))
        (t⁻¹ - d / (c + d * t)) t := by
      have hD' : a * d + -(b * c) ≠ 0 := fun h => hD (by linear_combination -h)
      refine ((((hasDerivAt_id' t).const_mul (a * d + -(b * c))).fun_mul
        ((Dq.fun_inv q0).mul_const a⁻¹)).clog cS.self_of_nhds).congr_deriv ?_
      field_simp
      ring
    have DT : HasDerivAt (fun v => Complex.log ((b * c + -(a * d)) * ((c + d * v)⁻¹ * b⁻¹)))
        (-(d / (c + d * t))) t := by
      have hD' : b * c + -(a * d) ≠ 0 := hD
      refine ((((Dq.fun_inv q0).mul_const b⁻¹).const_mul (b * c + -(a * d))).clog
        cT.self_of_nhds).congr_deriv ?_
      field_simp
    have ne : ∀ {z β' β : ℂ}, z ≠ 0 → β' = β * z → β' / z = β := fun h h' => (div_eq_iff h).2 h'
    have n₁ : 1 + b * t * a⁻¹ ≠ 0 := fun h => p0 (by field_simp at h; linear_combination h)
    have n₂ : 1 + d * t * c⁻¹ ≠ 0 := fun h => q0 (by field_simp at h; linear_combination h)
    have n₃ : d * (a + b * t) * ((c + d * t)⁻¹ * b⁻¹) ≠ 0 := mul_ne_zero (mul_ne_zero hd p0)
      (mul_ne_zero (inv_ne_zero q0) (inv_ne_zero hb))
    have n₄ : c * (a + b * t) * ((c + d * t)⁻¹ * a⁻¹) ≠ 0 := mul_ne_zero (mul_ne_zero hc p0)
      (mul_ne_zero (inv_ne_zero q0) (inv_ne_zero ha))
    obtain ⟨P₁, Q₁⟩ := hasDerivAt_polyLog_two pl ((Dx b a⁻¹).const_add 1) n₁ e₁.self_of_nhds
      cX.self_of_nhds
    obtain ⟨P₂, Q₂⟩ := hasDerivAt_polyLog_two pl ((Dx d c⁻¹).const_add 1) n₂ e₂.self_of_nhds
      cY.self_of_nhds
    obtain ⟨P₃, Q₃⟩ := hasDerivAt_polyLog_two pl ((Dp.const_mul d).fun_mul
      ((Dq.fun_inv q0).mul_const b⁻¹)) n₃ e₃.self_of_nhds cT.self_of_nhds
    obtain ⟨P₄, Q₄⟩ := hasDerivAt_polyLog_two pl ((Dp.const_mul c).fun_mul
      ((Dq.fun_inv q0).mul_const a⁻¹)) n₄ e₄.self_of_nhds cS.self_of_nhds
    rw [ne (β := b / (a + b * t)) n₁ (by field_simp)] at P₁ Q₁
    rw [ne (β := d / (c + d * t)) n₂ (by field_simp)] at P₂ Q₂
    rw [ne (β := b / (a + b * t) - d / (c + d * t)) n₃ (by field_simp; ring)] at P₃ Q₃
    rw [ne (β := b / (a + b * t) - d / (c + d * t)) n₄ (by field_simp; ring)] at P₄ Q₄
    have H := hasDerivAt_three_logs DX DY DA DB DR DS DT P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄
    refine ⟨?_, (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
    · have k₁ : ∀ᶠ x in 𝓝 t, (offLog E).lnDefined (-(b * x * a⁻¹)) := cX
      have k₂ : ∀ᶠ x in 𝓝 t, (offLog E).lnDefined (a + b * x) := cA
      have k₃ : ∀ᶠ x in 𝓝 t, (offLog E).lnDefined (c + d * x) := cB
      have k₄ : ∀ᶠ x in 𝓝 t, (offLog E).lnDefined (-(d * x * c⁻¹)) := cY
      have k₅ : ∀ᶠ x in 𝓝 t, (offLog E).lnDefined (a * (c + d * x) * ((a + b * x)⁻¹ * c⁻¹)) := cR
      have k₆ : ∀ᶠ x in 𝓝 t,
        (offLog E).lnDefined ((a * d + -(b * c)) * x * ((c + d * x)⁻¹ * a⁻¹)) := cS
      have k₇ : ∀ᶠ x in 𝓝 t, (offLog E).lnDefined ((b * c + -(a * d)) * ((c + d * x)⁻¹ * b⁻¹)) := cT
      simp only [ha, hc, hb, not_false_eq_true, true_or, true_and, and_true]
      have hp' : ∀ Q : ℂ → Prop, ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ Q x := fun _ =>
        hp.mono fun _ h => .inl h
      have hq' : ∀ Q : ℂ → Prop, ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ Q x := fun _ =>
        hq.mono fun _ h => .inl h
      repeat' first | assumption | exact hp' _ | exact hq' _ | apply And.intro
    · have hl : (offLog E).ln = Complex.log := rfl
      simp only [hl]
    · have hl : (offLog E).ln = Complex.log := rfl
      simp only [hl]

end OSR.Rubi.S3_3
