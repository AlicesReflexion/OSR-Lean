module

public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem integerFrequency (u : ℂ) (hu : Complex.exp (2*(Real.pi:ℂ)*u) = 1) :
    ∃ k : ℤ, u*Complex.I = k := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hu
  have p : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have he : u = (k:ℂ)*Complex.I := by
    apply mul_left_cancel₀ p
    linear_combination hk
  refine ⟨-k,?_⟩
  rw [he,mul_assoc,Complex.I_mul_I]
  push_cast
  ring

theorem expLog (a b y : ℂ) (k : ℤ) (hb : b = k) (hy : y ≠ 0) :
    HasDerivAt (fun z => Complex.exp (a+b*Complex.log z))
      (Complex.exp (a+b*Complex.log y)*b/y) y := by
  subst b
  have he : (fun z => Complex.exp (a+(k:ℂ)*Complex.log z)) =ᶠ[𝓝 y]
      fun z => Complex.exp a * z^k := by
    filter_upwards [eventually_ne_nhds hy] with z hz
    rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_log hz]
  apply ((((hasDerivAt_zpow k y (Or.inl hy)).const_mul (Complex.exp a)).congr_of_eventuallyEq he).congr_deriv)
  rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_log hy,zpow_sub_one₀ hy]
  ring

theorem trigAt (a b y : ℂ) (k : ℤ) (hb : b*Complex.I = k) (hy : y ≠ 0) :
    HasDerivAt (fun z => Complex.sin (a+b*Complex.log z)) (Complex.cos (a+b*Complex.log y)*(b/y)) y ∧
    HasDerivAt (fun z => Complex.cos (a+b*Complex.log z)) (-Complex.sin (a+b*Complex.log y)*(b/y)) y := by
  let U z := Complex.exp (a*Complex.I+(b*Complex.I)*Complex.log z)
  let V z := Complex.exp (-a*Complex.I+(-(b*Complex.I))*Complex.log z)
  have eU (z : ℂ) : Complex.exp ((a+b*Complex.log z)*Complex.I) = U z := by
    unfold U; congr 1; ring
  have eV (z : ℂ) : Complex.exp (-(a+b*Complex.log z)*Complex.I) = V z := by
    unfold V; congr 1; ring
  have u : HasDerivAt U (U y*(b*Complex.I)/y) y := expLog _ _ _ k hb hy
  have v : HasDerivAt V (V y* -(b*Complex.I)/y) y := expLog _ _ _ (-k) (by rw [hb]; push_cast; rfl) hy
  simp only [Complex.sin,Complex.cos,eU,eV]
  constructor
  · apply ((((v.sub u).mul_const Complex.I).div_const 2).congr_deriv)
    ring_nf
    simp [Complex.I_sq]
    ring
  · apply (((u.add v).div_const 2).congr_deriv)
    ring

end

end OSR.Toolkit
