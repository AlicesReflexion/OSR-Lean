module

public import OSR.Toolkit.MathlibImports
public import OSR.FractionalPower.InverseFunctions
public import OSR.HeadSemantics

@[expose] public section
noncomputable section

/-! Square roots, for both domains: `RootCalc` collects what the proofs use about the square root of an interpretation, so that one proof serves ℝ and ℂ. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The square root of an interpretation. -/
structure RootCalc (I : Interp 𝕜) : Prop where
  sq : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u
  deriv : ∀ u, I.rootDefined u 2 → u ≠ 0 →
    HasDerivAt (fun v => I.root v 2) (2⁻¹ * (I.root u 2)⁻¹) u
  pos : ∀ c, I.lt 0 c → I.rootDefined c 2 ∧ I.root c 2 ≠ 0
  pi_mul : ∀ c, I.lt 0 c → I.rootDefined (I.pi * c) 2 ∧
    I.root (I.pi * c) 2 = I.root I.pi 2 * I.root c 2
  pi_ne : I.root I.pi 2 ≠ 0
  neg_pos : ∀ c, I.lt c 0 → I.lt 0 (-c)

theorem RootCalc.real (E : Ext ℝ) : RootCalc (Interp.real.withExt E) where
  sq _ h := Real.sq_sqrt h.2
  deriv := InvCalc.real.root
  pos c hc := ⟨⟨(intValue?_eq _ _).2 (by norm_num), le_of_lt hc⟩, (Real.sqrt_pos.2 hc).ne'⟩
  pi_mul c hc := ⟨⟨(intValue?_eq _ _).2 (by norm_num), (mul_pos Real.pi_pos hc).le⟩,
    Real.sqrt_mul Real.pi_pos.le c⟩
  pi_ne := (Real.sqrt_pos.2 Real.pi_pos).ne'
  neg_pos _ hc := _root_.neg_pos.2 hc

theorem complex_sqrt_pi : FnC.sqrt (Real.pi : ℂ) = (√Real.pi : ℝ) := by
  rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

theorem RootCalc.complex (E : Ext ℂ) : RootCalc (Interp.complex.withExt E) := by
  have hpos : ∀ c : ℂ, Interp.complex.lt 0 c → ∃ r : ℝ, 0 < r ∧ c = r := fun c hc =>
    ⟨c.re, by simpa using hc.2.2, Complex.ext (by simp) (by simpa using hc.2.1)⟩
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hsl : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ Complex.slitPlane := fun r hr =>
    Or.inl (by simpa using hr)
  have hne : ∀ u : ℂ, u ≠ 0 → FnC.sqrt u ≠ 0 := fun u hu => by
    simp [FnC.sqrt, Complex.cpow_eq_zero_iff, hu]
  refine ⟨fun u _ => by simp [Interp.withExt, Interp.complex, FnC.sqrt], InvCalc.complex.root,
    fun c hc => ?_, fun c hc => ?_, ?_, fun c hc => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hpos c hc
    exact ⟨⟨h2, Or.inl (hsl r hr)⟩, hne _ (Complex.slitPlane_ne_zero (hsl r hr))⟩
  · obtain ⟨r, hr, rfl⟩ := hpos c hc
    refine ⟨⟨h2, Or.inl ?_⟩, ?_⟩
    · have := hsl _ (mul_pos Real.pi_pos hr)
      simpa [Interp.withExt, Interp.complex] using this
    · exact Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hr.le _
  · exact hne (Real.pi : ℂ) (by exact_mod_cast Real.pi_ne_zero)
  · obtain ⟨h1, h3, h4⟩ := hc
    exact ⟨h3, by simpa using h1, by simpa using h4⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `√(π/2) √(2/π) = 1`. -/
theorem rootPiHalf_real (E : Ext ℝ) : let I := Interp.real.withExt E
    I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1 := by
  have h1 : 0 < Real.pi * 2⁻¹ := by positivity
  have h2 : 0 < 2 * Real.pi⁻¹ := by positivity
  refine ⟨((RootCalc.real E).pos _ h1).1, ((RootCalc.real E).pos _ h2).1, ?_⟩
  change √(Real.pi * 2⁻¹) * √(2 * Real.pi⁻¹) = 1
  rw [← Real.sqrt_mul h1.le, show Real.pi * 2⁻¹ * (2 * Real.pi⁻¹) = 1 by field_simp, Real.sqrt_one]

theorem rootPiHalf_complex (E : Ext ℂ) : let I := Interp.complex.withExt E
    I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1 := by
  have h1 : 0 < Real.pi * 2⁻¹ := by positivity
  have h2 : 0 < 2 * Real.pi⁻¹ := by positivity
  have e1 : (Real.pi : ℂ) * 2⁻¹ = ((Real.pi * 2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have e2 : 2 * (Real.pi : ℂ)⁻¹ = ((2 * Real.pi⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hp : ∀ r : ℝ, 0 < r → (Interp.complex.withExt E).lt 0 (r : ℂ) := fun r hr =>
    ⟨by simp, by simp, by simpa using hr⟩
  refine ⟨((RootCalc.complex E).pos _ (e1 ▸ hp _ h1)).1,
    ((RootCalc.complex E).pos _ (e2 ▸ hp _ h2)).1,
    ?_⟩
  change FnC.sqrt ((Real.pi : ℂ) * 2⁻¹) * FnC.sqrt (2 * (Real.pi : ℂ)⁻¹) = 1
  rw [e1, e2, FnC.sqrt, FnC.sqrt, ← Complex.mul_cpow_ofReal_nonneg h1.le h2.le,
    ← Complex.ofReal_mul, show Real.pi * 2⁻¹ * (2 * Real.pi⁻¹) = 1 by field_simp, Complex.ofReal_one, Complex.one_cpow]

end

end OSR.Toolkit
