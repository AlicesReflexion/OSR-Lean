module

public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rubi.C5.S5_3_6.Stated2
public import OSR.Toolkit.LocallyConstantBases

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: a locally constant factor -/

namespace OSR.Rubi.S5_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
/-- `rule41` with `arctan(a + b x)` in the remaining integral, where RUBI has `arctan(a x)`, for a function `u`. -/
def rule41_corrected : CRule := {rule41 with
  id := rule41.id ++ "_corrected"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
      (.app2 .add (.int 1) (.pow (.var "a") (.int 2))))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))]}

noncomputable def rule41_corrected.heads : List OSR.HeadSem := []

/-- The factor `(c + d x + e x²)^p/(1 + (a + b x)²)^p` is locally constant. -/
theorem rule41_corrected_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule41_corrected.conditions rule41_corrected.body F' [((.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))), .var "p")]) :
    AntiderivRecHoldsF I P "x" rule41_corrected.conditions F' rule41_corrected.result rule41_corrected.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rule41_corrected, rule41] at hc hF ⊢
  slope_values [rule41_corrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "n" = n at *
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨⟨hu, hU⟩, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have Z0 := L.pow.ne_zero _ _ hz
  have y0 := L.alg.ne_zero _ _ hz
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have e1 : b ^ 2 * (c + d * x + e * x ^ 2) = e * (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) := by
      linear_combination h2 + b * x * h1
    have e2 : (d + 2 * e * x) * (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) -
        (2 * a * b + 2 * b ^ 2 * x) * (c + d * x + e * x ^ 2) = 0 := by
      refine (mul_eq_zero.1 (?_ : b * _ = 0)).resolve_left b0
      linear_combination (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) * h1 - (2 * a + 2 * b * x) * e1
    generalize c + d * x + e * x ^ 2 = U at *
    generalize 1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2 = Z at *
    field_simp
    linear_combination p * e2
  · generalize P.pow (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) p = r at *
    field_simp

theorem rule41_corrected_v2fractional_real : rule41_corrected.HoldsFX rule41_corrected.heads .real :=
  ⟨by simp [Supported, rule41_corrected.heads], fun E _ => rule41_corrected_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env _ x _ _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rule41_corrected]
      exact .inl (by nlinarith [sq_nonneg (env "a" + env "b" * x)]))⟩

/-- Off the branch cut of `(1 + (a + b x)²)^p`, over ℂ. -/
theorem rule41_corrected_v2fractional_complex : rule41_corrected.HoldsFX rule41_corrected.heads .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule41_corrected.heads])
    (fun E => cutThin_bases fun env hc t _ _ e he => by
      slope_values [rule41_corrected] at hc
      obtain rfl := List.mem_singleton.1 he
      have h1 : ∀ v : ℂ, HasDerivAt (fun v => v) 1 v := hasDerivAt_id'
      refine ⟨.of_forall fun v => ?_, ((varies_quadratic (b := 2 * env "a" * env "b")
        (c := env "b" ^ 2) (⟨fun _ => 1, .of_forall fun v => ⟨h1 v, one_ne_zero⟩⟩ : Varies t fun v => v)
        (.of_forall fun v => (h1 v).differentiableAt)
        (.inr (pow_ne_zero 2 hc.2.2))).const_add (1 + env "a" ^ 2)).congr fun v => ?_⟩ <;>
        slope_values [Conds]
      ring)
    (.inl rfl)
    fun E => rule41_corrected_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp))

/-- `rule77` with `arctan(1/(a + b x))` in the remaining integral, where RUBI has `arctan(1/(a x))`, for a function `u`. -/
def rule77_corrected : CRule := {rule77 with
  id := rule77.id ++ "_corrected"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
      (.app2 .add (.int 1) (.pow (.var "a") (.int 2))))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))]}

noncomputable def rule77_corrected.heads : List OSR.HeadSem := []

/-- The factor `(c + d x + e x²)^p/(1 + (a + b x)²)^p` is locally constant. -/
theorem rule77_corrected_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule77_corrected.conditions rule77_corrected.body F' [((.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))), .var "p")]) :
    AntiderivRecHoldsF I P "x" rule77_corrected.conditions F' rule77_corrected.result rule77_corrected.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rule77_corrected, rule77] at hc hF ⊢
  slope_values [rule77_corrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "n" = n at *
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨⟨hu, hU⟩, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have Z0 := L.pow.ne_zero _ _ hz
  have y0 := L.alg.ne_zero _ _ hz
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have e1 : b ^ 2 * (c + d * x + e * x ^ 2) = e * (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) := by
      linear_combination h2 + b * x * h1
    have e2 : (d + 2 * e * x) * (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) -
        (2 * a * b + 2 * b ^ 2 * x) * (c + d * x + e * x ^ 2) = 0 := by
      refine (mul_eq_zero.1 (?_ : b * _ = 0)).resolve_left b0
      linear_combination (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) * h1 - (2 * a + 2 * b * x) * e1
    generalize c + d * x + e * x ^ 2 = U at *
    generalize 1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2 = Z at *
    field_simp
    linear_combination p * e2
  · generalize P.pow (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) p = r at *
    field_simp

theorem rule77_corrected_v2fractional_real : rule77_corrected.HoldsFX rule77_corrected.heads .real :=
  ⟨by simp [Supported, rule77_corrected.heads], fun E _ => rule77_corrected_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env _ x _ _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rule77_corrected]
      exact .inl (by nlinarith [sq_nonneg (env "a" + env "b" * x)]))⟩

/-- Off the branch cut of `(1 + (a + b x)²)^p`, over ℂ. -/
theorem rule77_corrected_v2fractional_complex : rule77_corrected.HoldsFX rule77_corrected.heads .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule77_corrected.heads])
    (fun E => cutThin_bases fun env hc t _ _ e he => by
      slope_values [rule77_corrected] at hc
      obtain rfl := List.mem_singleton.1 he
      have h1 : ∀ v : ℂ, HasDerivAt (fun v => v) 1 v := hasDerivAt_id'
      refine ⟨.of_forall fun v => ?_, ((varies_quadratic (b := 2 * env "a" * env "b")
        (c := env "b" ^ 2) (⟨fun _ => 1, .of_forall fun v => ⟨h1 v, one_ne_zero⟩⟩ : Varies t fun v => v)
        (.of_forall fun v => (h1 v).differentiableAt)
        (.inr (pow_ne_zero 2 hc.2.2))).const_add (1 + env "a" ^ 2)).congr fun v => ?_⟩ <;>
        slope_values [Conds]
      ring)
    (.inl rfl)
    fun E => rule77_corrected_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp))

end

end OSR.Rubi.S5_3_6
