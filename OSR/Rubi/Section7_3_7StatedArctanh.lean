module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Stated.Section7_3_7

@[expose] public section

/-! # RUBI 7.3.7: `arctanh` of hyperbolic functions, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`,
  using `FunCalc.real`
for `tanh = sinh / cosh` in terms of `exp`, and `InvCalc.real` for the derivative of `arctanh`. -/

namespace OSR.Rubi.Section7_3_7StatedArctanh

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `tanh y = (e^(2y) - 1) / (e^(2y) + 1)`, with `e^(2y) = e^y e^y`. -/
private theorem tform (y : ℝ) :
    Interp.real.fn .tanh y = (Interp.real.exp y * Interp.real.exp y - 1) *
      (Interp.real.exp y * Interp.real.exp y + 1)⁻¹ := by
  have hX : 0 < Interp.real.exp y := Real.exp_pos y
  rw [FunCalc.real.tanh_eq, FunCalc.real.sinh_exp, FunCalc.real.cosh_exp]
  have h1 : Interp.real.exp y * Interp.real.exp y + 1 ≠ 0 := by positivity
  have h2 : Interp.real.exp y + (Interp.real.exp y)⁻¹ ≠ 0 := by positivity
  field_simp

/-- Where `arctanh (c + d tanh y)⁻¹` is defined, the denominators of the rule are nonzero. -/
private theorem dens {c d y : ℝ}
    (h : Interp.real.fnDefined .arctanh (c + d * Interp.real.fn .tanh y)⁻¹) :
    1 + -c + d + (1 + -c + -d) * Interp.real.exp (y + y) ≠ 0 ∧
      1 + c + -d + (1 + c + d) * Interp.real.exp (y + y) ≠ 0 := by
  have h : -1 < (c + d * Interp.real.fn .tanh y)⁻¹ ∧ (c + d * Interp.real.fn .tanh y)⁻¹ < 1 := h
  have hX : 0 < Interp.real.exp y := Real.exp_pos y
  have hE : Interp.real.exp (y + y) = Interp.real.exp y * Interp.real.exp y :=
    FunCalc.real.exp_add y y
  have h1 : Interp.real.exp y * Interp.real.exp y + 1 ≠ 0 := by positivity
  have s1 : c + d * Interp.real.fn .tanh y ≠ 1 := fun h' => by rw [h', inv_one] at h; linarith
  have s2 : c + d * Interp.real.fn .tanh y ≠ -1 := fun h' => by
    rw [h'] at h
    norm_num at h
  rw [tform] at s1 s2
  rw [hE]
  constructor
  · intro h0
    apply s1
    field_simp
    linear_combination -h0
  · intro h0
    apply s2
    field_simp
    linear_combination h0

/-- 7.3.7 #30, `x arctanh (c + d tanh(a + b x))⁻¹` by parts: with `tanh y = (e^(2y) - 1) /
  (e^(2y) + 1)`
the two integrals cancel `x` times the derivative of `arctanh (c + d tanh(a + b x))⁻¹`. -/
theorem rubi734r30_holdsF_real : Rubi.Section7_3_7.rubi734r30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_7.rubi734r30.conditions
    Rubi.Section7_3_7.rubi734r30.body Rubi.Section7_3_7.rubi734r30.result
      Rubi.Section7_3_7.rubi734r30.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_7.rubi734r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hT, hS⟩, hW⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, c + d * Interp.real.fn .tanh (a + b * x) ≠ 0 := hS.mono fun x h => by
    rcases h with h | h
    · exact h
    · exact h.elim (fun h => h.ne') fun h => h.1
  have hE : ∀ v : ℝ, 2 * a + 2 * b * v = (a + b * v) + (a + b * v) := fun v => by ring
  refine ⟨⟨(hs.and hW).mono fun x h => Or.inl (by rw [hE]; exact (dens h.2).1),
    (hs.and hW).mono fun x h => Or.inl (by rw [hE]; exact (dens h.2).2)⟩,
      fun Φ i1 i2 => ⟨⟨⟨hT, hS⟩, hW⟩, ?_⟩⟩
  have hs0 := hs.self_of_nhds
  have hw0 := hW.self_of_nhds
  have hC0 : Interp.real.fn .cosh (a + b * t) ≠ 0 := FunCalc.real.tanh_ne _ hT.self_of_nhds
  have L : HasDerivAt (fun x => a + b * x) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have dS := (FunCalc.real.sinh (a + b * t)).comp t L
  have dC := (FunCalc.real.cosh (a + b * t)).comp t L
  have dT : HasDerivAt (fun x => Interp.real.fn .tanh (a + b * x)) _ t :=
    (dS.mul (dC.inv hC0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Function.comp, Pi.mul_apply, Pi.inv_apply]
      exact FunCalc.real.tanh_eq _)
  have dW := ((dT.const_mul d).const_add c).inv hs0
  have hA0 := InvCalc.real.arctanh _ hw0
  have dA := HasDerivAt.comp t (h := fun x => (c + d * Interp.real.fn .tanh (a + b * x))⁻¹)
    hA0 dW
  have hq := InvCalc.real.arctanh_ne _ hw0
  have main := (((hasDerivAt_id t).mul dA).add (i1.const_mul (b * (1 + -c + -d)))).sub
    (i2.const_mul (b * (1 + c + d)))
  refine (main.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [Function.comp, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
    ring
  · obtain ⟨p1, p2⟩ := dens hw0
    rw [hE t]
    simp only [Function.comp_apply, Pi.inv_apply, id]
    generalize Interp.real.fn .arctanh (c + d * Interp.real.fn .tanh (a + b * t))⁻¹ = A
    have hX : 0 < Interp.real.exp (a + b * t) := Real.exp_pos _
    rw [FunCalc.real.exp_add] at p1 p2 ⊢
    rw [tform] at hq hs0 ⊢
    rw [FunCalc.real.sinh_exp, FunCalc.real.cosh_exp]
    generalize Interp.real.exp (a + b * t) = X at *
    have h1 : X * X + 1 ≠ 0 := by positivity
    have h2 : X + X⁻¹ ≠ 0 := by positivity
    have h3 : X ≠ 0 := hX.ne'
    have hN : c * (X ^ 2 + 1) + d * (X ^ 2 - 1) ≠ 0 := fun h => hs0 (by
      field_simp
      linear_combination h)
    have hD : (c * (X ^ 2 + 1) + d * (X ^ 2 - 1)) ^ 2 - (X ^ 2 + 1) ^ 2 ≠ 0 := fun h => hq (by
      field_simp
      linear_combination h)
    have q1 : 1 + -c + d + X ^ 2 * (1 + -c + -d) ≠ 0 := by
      convert p1 using 1
      ring
    have q2 : 1 + c + -d + X ^ 2 * (1 + c + d) ≠ 0 := by
      convert p2 using 1
      ring
    field_simp
    ring

end OSR.Rubi.Section7_3_7StatedArctanh
