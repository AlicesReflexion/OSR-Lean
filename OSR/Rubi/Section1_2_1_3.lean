module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp44Algebra
public import OSR.Handoff.MixedTransfer

@[expose] public section

/-! # RUBI 4.17.3.0 §1.2.1.3: two affine powers and a quadratic power -/

namespace OSR.Rubi.Section1_2_1_3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR.Lp44Algebra (r1213c9)
open OSR.MixedTransfer
open OSR.AffineTransfer (combine increment offset ratio)
open OSR.LinearParts (affine)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Distribute the quadratic across the residuals without changing either exponent. -/
private theorem r1213c9_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1213c9.conditions r1213c9.body r1213c9.result
      r1213c9.integrals := by
  intro env _ t hF
  simp [r1213c9, DefinedF, evalF, recEnv] at hF ⊢
  refine ⟨hF, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul (env "b")).add h2 using 1
  ring

theorem r1213c9_holdsF_real : r1213c9.HoldsF .real :=
  r1213c9_holdsF Interp.real PowerExt.real

theorem r1213c9_holdsF_complex : r1213c9.HoldsF .complex :=
  r1213c9_holdsF Interp.complex PowerExt.complex

variable [CharZero 𝕜]

/-- Transfer a linear factor by increasing the exponent of the first affine base by one. -/
private theorem quadraticTransfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cs : List Cond) (he_mem : Cond.ne (.var "e") (.int 0) ∈ cs) :
    AntiderivRecHoldsF I P "x" cs quadraticTransfer.body quadraticTransfer.result
      quadraticTransfer.integrals := by
  intro env hcs t hF
  have he := hcs _ he_mem
  norm_num [CondF, DefinedF, evalF] at he
  simp [quadraticTransfer, weighted, quadratic, affine, combine, offset, ratio, increment,
    DefinedF, evalF, recEnv] at hF ⊢
  obtain ⟨hL, hQ⟩ := hF
  refine ⟨⟨⟨hL, hQ⟩, ⟨hL.mono fun _ h => K.defined_add_one h, hQ⟩⟩,
    fun Φ h1 h2 => ⟨Or.inl he, ?_⟩⟩
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  rw [K.pow_add_one m (K.ne_zero _ _ hL.self_of_nhds)] at h2
  simp only [K.pow_neg_one]
  convert (h1.const_mul (f - d * (g * e⁻¹))).add (h2.const_mul (g * e⁻¹)) using 1
  rw [OSR.AffineTransfer.exchange d e f g t he]
  ring

theorem negativePoleTransfer_holdsF_real : negativePoleTransfer.HoldsF .real :=
  quadraticTransfer_holdsF Interp.real PowerExt.real PowerCalc.real _ (by simp [negativePoleTransfer])

theorem negativePoleTransfer_holdsF_complex : negativePoleTransfer.HoldsF .complex :=
  quadraticTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ (by simp [negativePoleTransfer])

theorem negativeQuadraticTransfer_holdsF_real : negativeQuadraticTransfer.HoldsF .real :=
  quadraticTransfer_holdsF Interp.real PowerExt.real PowerCalc.real _ (by simp [negativeQuadraticTransfer])

theorem negativeQuadraticTransfer_holdsF_complex : negativeQuadraticTransfer.HoldsF .complex :=
  quadraticTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ (by simp [negativeQuadraticTransfer])

theorem quadraticTransfer_holdsF_real : quadraticTransfer.HoldsF .real :=
  quadraticTransfer_holdsF Interp.real PowerExt.real PowerCalc.real _ (by simp [quadraticTransfer])

theorem quadraticTransfer_holdsF_complex : quadraticTransfer.HoldsF .complex :=
  quadraticTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ (by simp [quadraticTransfer])

end OSR.Rubi.Section1_2_1_3
