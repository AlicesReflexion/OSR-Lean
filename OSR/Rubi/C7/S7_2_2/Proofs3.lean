module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.C7.S7_2_2.Stated

@[expose] public section

/-!
# RUBI 7.2.2 #1 over ℝ and ℂ

The substitution `u = a + b arccosh(c x)`, with `cosh (arccosh z) = z`.
-/

namespace OSR.Rubi.S7_2_2

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 7.2.2 #1: rewriting as another integral. -/
theorem rule1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) (ic : InvCalc I)
    (chc : CoshCalc I) (cv : CoshValues I) (fc : FunCalc I) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals
      rule1.substs := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨-, -, hb, hc⟩ := hcs
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hr := chc.mul_near ic hbb
  obtain ⟨r1, r2⟩ := hr.1.self_of_nhds
  obtain ⟨n1, n2⟩ := hr.2.self_of_nhds
  have q1 := ic.root_sq _ r1
  have q2 := ic.root_sq _ r2
  have hz := cv.cosh_arccosh _ hbb.self_of_nhds
  have hs := cv.sinh_arccosh _ hbb.self_of_nhds
  have hA := chc.arccosh _ hbb.self_of_nhds (ic.radicand_ne r1 n1)
  have e : ∀ y, -(a * b⁻¹) + (a + b * y) * b⁻¹ = y := fun y => by field_simp; ring
  have hh : ContinuousAt (fun x => I.fn .cosh (-(a * b⁻¹) + x * b⁻¹))
      (a + b * I.fn .arccosh (c * t)) :=
    (chain (f := fun x => -(a * b⁻¹) + x * b⁻¹) (fc.cosh _)
      (((hasDerivAt_id' (a + b * I.fn .arccosh (c * t))).mul_const _).const_add _)).continuousAt
  have hu1 := hh.eventually_ne (y := 0) (by simp only [e, hz]; exact mul_ne_zero hc ht)
  have hu2 := hu1.mono fun x h => fc.tanh_of _ h
  have hu3 := K.defined_nhds _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => a + b * I.fn .arccosh (c * v)) h1
    (((chain (f := fun v => c * v) hA ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
      _)).const_mul _).congr_deriv ?_
  simp only [e, fc.tanh_eq, hz, hs]
  clear hu1 hu2 hu3 hh h1 hA hr hbb hbc hbd hz hs e
  generalize P.pow (a + b * I.fn .arccosh (c * t)) n = W
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rule1_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real
    CoshValues.real FunCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rule1_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    CoshCalc.complex CoshValues.complex FunCalc.complex

end OSR.Rubi.S7_2_2
