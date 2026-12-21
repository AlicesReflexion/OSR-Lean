module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

abbrev sourceNestedPower_v (s : String) : Expr := .var s

abbrev sourceNestedPower_add (a b : Expr) : Expr := .app2 .add a b

abbrev sourceNestedPower_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev sourceNestedPower_pow (a b : Expr) : Expr := .pow a b

abbrev inv (a : Expr) : Expr := sourceNestedPower_pow a (.int (-1))

abbrev body : Expr := sourceNestedPower_pow (sourceNestedPower_pow (sourceNestedPower_v "F") (sourceNestedPower_mul (sourceNestedPower_v "c")
  (sourceNestedPower_add (sourceNestedPower_v "a") (sourceNestedPower_mul (sourceNestedPower_v "b") (sourceNestedPower_v "x"))))) (sourceNestedPower_v "n")

theorem affineIntegerSlope {a b c t : ℂ}
    (h : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (c * (a + b * w)) = some k) : c * b = 0 := by
  by_contra hcb
  have path : ContinuousAt (fun s : ℝ => t + (s : ℂ) * (Complex.I / (c*b))) 0 := by
    fun_prop
  have hp : ∀ᶠ s : ℝ in 𝓝 0, ∃ k : ℤ,
      intValue? (c * (a + b * (t + (s : ℂ) * (Complex.I / (c*b))))) = some k :=
    (show Tendsto _ _ (𝓝 t) by simpa using path.tendsto).eventually h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨k, hk⟩ := hb (y := ε/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]; linarith)
  obtain ⟨j, hj⟩ := h.self_of_nhds
  rw [intValue?_eq] at hk hj
  have heq : c*(a+b*(t+((ε/2 : ℝ) : ℂ)*(Complex.I/(c*b)))) =
      c*(a+b*t)+((ε/2 : ℝ) : ℂ)*Complex.I := by
    have hc : c ≠ 0 := by intro h; simp [h] at hcb
    have hb0 : b ≠ 0 := by intro h; simp [h] at hcb
    field_simp [hc, hb0]
    ring
  rw [heq, hj] at hk
  have hh := congrArg Complex.im hk
  simp at hh
  linarith

/-- With this integer-exponent interpretation, every neighbourhood on which the
input exists forces b*c = 0. No extra guard can give this body and output
a nonempty domain on which they constitute an antiderivative. -/
theorem rubi23r1_undefined_on_source (env : String → ℂ) (t : ℂ)
    (dom : ∀ᶠ w in 𝓝 t, Defined Interp.complex (Function.update env "x" w) Rubi.S2_3.listRule1.body) :
    ¬ Defined Interp.complex (Function.update env "x" t) Rubi.S2_3.listRule1.result := by
  have values : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, intValue? (env "c"*(env "a"+env "b"*w)) = some n := by
    filter_upwards [dom] with w hw
    change Defined Interp.complex _ body at hw
    obtain ⟨n, hn, _⟩ := hw.1.2.2
    exact ⟨n,by simpa [eval, Interp.complex, sourceNestedPower_add, sourceNestedPower_mul, sourceNestedPower_v] using hn⟩
  have cb := affineIntegerSlope values
  have bc : env "b"*env "c" = 0 := by simpa [mul_comm] using cb
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  change ¬ Defined Interp.complex _ (sourceNestedPower_mul body (inv (sourceNestedPower_mul (sourceNestedPower_mul (sourceNestedPower_mul (sourceNestedPower_v "b") (sourceNestedPower_v "c")) (sourceNestedPower_v "n")) (.app1 .ln (sourceNestedPower_v "F")))))
  simp [Defined,eval,Interp.complex,im,bc]

end

end OSR.Toolkit
