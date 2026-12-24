module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_4.Proofs26
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Toolkit.ArctanSum
public import OSR.Toolkit.CutResultLaws

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: `1/((d + e x²) (a + b arccot(c x)) (a + b arctan(c x)))` -/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- `2 a + b (arccot(c x) + arctan(c x))` is not 0. -/
theorem sum_ne_zero [CharZero 𝕜] (T : ArctanSum I) {a b z : 𝕜} (z0 : z ≠ 0) (h1 : I.arctanDefined z)
    (h2 : I.arctanDefined z⁻¹) (h3 : ¬4 * a + b * I.pi = 0) (h4 : ¬4 * a + -1 * b * I.pi = 0) :
    2 * a + b * I.arctan z⁻¹ + b * I.arctan z ≠ 0 := by
  intro h
  rcases T z z0 h1 h2 with hs | hs
  · exact h3 (by linear_combination 2 * h - b * hs)
  · exact h4 (by linear_combination 2 * h - b * hs)

/-- The derivative of the result, at a point where the integrand has a value. -/
theorem log_quotient [CharZero 𝕜] (A : ArctanCalc I) {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : LogOn g S)
    {a b c d e t : 𝕜} (he : e = c ^ 2 * d) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (t0 : c * t ≠ 0)
    (h1 : I.arctanDefined (c * t)) (h2 : I.arctanDefined (c * t)⁻¹)
    (s1 : S (a + b * I.arctan (c * t)⁻¹)) (s2 : S (a + b * I.arctan (c * t)))
    (hs : 2 * a + b * I.arctan (c * t)⁻¹ + b * I.arctan (c * t) ≠ 0) :
    HasDerivAt (fun v => (-1 * g (a + b * I.arctan (c * v)⁻¹) + g (a + b * I.arctan (c * v))) *
        (b * c * d * (2 * a + b * I.arctan (c * v)⁻¹ + b * I.arctan (c * v)))⁻¹)
      ((d + e * t ^ 2) * (a + b * I.arctan (c * t)⁻¹) * (a + b * I.arctan (c * t)))⁻¹ t := by
  have dI := hasDerivAt_arctan_mul_inv A t0 h2
  have dA := hasDerivAt_arctan_mul A h1
  have y1 := G.ne _ s1
  have y2 := G.ne _ s2
  have hS : HasDerivAt (fun v => 2 * a + b * I.arctan (c * v)⁻¹ + b * I.arctan (c * v)) 0 t :=
    (((dI.2.const_mul b).const_add (2 * a)).fun_add (dA.const_mul b)).congr_deriv (by ring)
  have hd := (hS.const_mul (b * c * d)).fun_inv (mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) hs)
  have hn := ((G.comp ((dI.2.const_mul b).const_add a) s1).const_mul (-1)).fun_add
    (G.comp ((dA.const_mul b).const_add a) s2)
  refine (hn.fun_mul hd).congr_deriv ?_
  have u0 := dI.1
  rw [he, show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
  clear hn hd hS dI dA
  generalize I.arctan (c * t)⁻¹ = p at *
  generalize I.arctan (c * t) = q at *
  generalize 1 + (c * t) ^ 2 = u at *
  rw [show 2 * a + b * p + b * q = (a + b * p) + (a + b * q) by ring] at hs ⊢
  generalize a + b * p = y at *
  generalize a + b * q = z at *
  field_simp
  ring

end

/-- `ln|u|` for `ln(u)`. -/
def rule137_real_form : CRule := {rule137 with
  id := rule137.id ++ "_real_form"
  result := .app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .add (.var "a")
      (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))))
      (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))))
    (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
      (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.var "b")
        (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))
        (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.int (-1)))}

/-- The heads `rule137_real_form` uses. -/
def rule137_real_form.heads : List OSR.HeadSem := []

theorem rule137_real_form_v2fractional_real : CRule.HoldsFX rule137_real_form.heads rule137_real_form .real := by
  refine ⟨by simp [Supported, rule137_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule137_real_form, rule137] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0, k1, k2⟩ := hc
  have A := ArctanCalc.realWith E
  have G := LogOn.abs E
  obtain ⟨⟨⟨t0, h2⟩, h1⟩, hy⟩ := hF.self_of_nhds
  obtain ⟨-, d0, y1⟩ := quadratic_facts he (left_ne_zero_of_mul hy)
  refine ⟨_, _, log_quotient A G he b0 c0 d0 t0 h1 h2 y1 (right_ne_zero_of_mul hy)
    (sum_ne_zero (.realWith E) t0 h1 h2 k1 k2), by ring, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  obtain ⟨⟨⟨v0, h2⟩, h1⟩, hy⟩ := hv
  exact ⟨⟨⟨⟨⟨v0, h2⟩, absDefined_real _ _⟩, (lnDefined_abs_real _ _).2 (quadratic_facts he (left_ne_zero_of_mul hy)).2.2⟩,
    ⟨h1, absDefined_real _ _⟩, (lnDefined_abs_real _ _).2 (right_ne_zero_of_mul hy)⟩, ⟨⟨v0, h2⟩, h1⟩,
    mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) (sum_ne_zero (.realWith E) v0 h1 h2 k1 k2)⟩

theorem rule137_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule137.conditions rule137.body rule137.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_cons_of_deriv (cutThin_of_moves (by decide)) fun env hc t hF => by
    simp only [rule137, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0, _⟩ := hc
    have A := ArctanCalc.offLog E
    refine ⟨fun v => env "b" * (-env "c" * (1 + (env "c" * v) ^ 2)⁻¹), hF.mono fun v hv => ⟨hv.1.1.1,
      ((hasDerivAt_arctan_mul_inv A hv.1.1.1.1 hv.2.2).2.const_mul (env "b")).const_add (env "a"), ?_⟩⟩
    exact mul_ne_zero b0 (mul_ne_zero (neg_ne_zero.2 c0) (inv_ne_zero (Complex.slitPlane_ne_zero hv.2.1)))) fun env hc t hF => by
    simp only [rule137, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0, _⟩ := hc
    have A := ArctanCalc.offLog E
    refine ⟨fun v => env "b" * (env "c" * (1 + (env "c" * v) ^ 2)⁻¹), hF.mono fun v hv => ⟨hv.1.1.2,
      ((hasDerivAt_arctan_mul A hv.2.2.1).const_mul (env "b")).const_add (env "a"), ?_⟩⟩
    exact mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero (Complex.slitPlane_ne_zero hv.2.2.1)))

/-- Off the branch cuts of the arctangents and of the logarithms in the result. -/
theorem rule137_v2fractional_complex : CRule.HoldsFX rule137.heads rule137 .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule137.heads]) (fun E _ => rule137_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule137, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0, k1, k2⟩ := hc
  have A := ArctanCalc.offLog E
  obtain ⟨⟨⟨⟨t0, h2⟩, h1⟩, hy⟩, s2, s1, -⟩ := hF.self_of_nhds
  obtain ⟨-, d0, -⟩ := quadratic_facts he (left_ne_zero_of_mul hy)
  refine ⟨_, _, log_quotient A (LogOn.offLog E) he b0 c0 d0 t0 h1 h2 s1 s2
    (sum_ne_zero (.offLog E) t0 h1 h2 k1 k2), by ring, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  obtain ⟨⟨⟨⟨v0, h2⟩, h1⟩, hy⟩, s2, s1, -⟩ := hv
  exact ⟨⟨⟨⟨v0, h2⟩, s1⟩, h1, s2⟩, ⟨⟨v0, h2⟩, h1⟩,
    mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) (sum_ne_zero (.offLog E) v0 h1 h2 k1 k2)⟩

end OSR.Rubi.S5_3_4
