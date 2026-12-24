module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_6.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionBoundaryTerm

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: `arcsinh(√(-1 + b x²))^n/√(-1 + b x²)`

`u = √(-1 + b x²)`, and `√(b x²)/(b x)` is locally constant. -/

namespace OSR.Rubi.S7_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule14.heads : List OSR.HeadSem := []

theorem rule14_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals rule14.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule14] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => I.root (-1 + env "b" * v ^ 2) 2, fun v => env "b" * v * (I.root (-1 + env "b" * v ^ 2) 2)⁻¹,
    fun v => I.root (env "b" * v ^ 2) 2 * (env "b" * v)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht _ => ?_⟩
  have hN : I.fnDefined .arcsinh (I.root (-1 + env "b" * t ^ 2) 2) := by tauto
  have hy : I.rootDefined (-1 + env "b" * t ^ 2) 2 := by tauto
  have r0 : I.root (-1 + env "b" * t ^ 2) 2 ≠ 0 := by tauto
  have y0 := ic.radicand_ne hy r0
  have rs := ic.root_sq _ hy
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have e1 : 1 + I.root (-1 + env "b" * t ^ 2) 2 ^ 2 = env "b" * t ^ 2 := by
    rw [rs]
    ring
  rw [e1] at hr z0
  have s0 := ic.root_ne hr z0
  have ss := ic.root_sq _ hr
  have t0 : t ≠ 0 := fun h => z0 (by rw [h]; ring)
  have dv : HasDerivAt (fun v => env "b" * v ^ 2) (env "b" * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (env "b")
  have d1 := (ic.root _ hy y0).comp t (dv.const_add (-1))
  have d2 := (ic.root _ hr z0).comp t dv
  have d3 : HasDerivAt (fun v => (env "b" * v)⁻¹) (-(env "b") * ((env "b" * t) ^ 2)⁻¹) t :=
    (((hasDerivAt_id' t).const_mul (env "b")).fun_inv (mul_ne_zero hc t0)).congr_deriv (by
      rw [mul_one, div_eq_mul_inv])
  simp only [e1]
  refine ⟨d1.congr_deriv (by field_simp), mul_ne_zero (mul_ne_zero hc t0) (inv_ne_zero r0),
    (d2.fun_mul d3).congr_deriv ?_, ?_⟩
  · clear d1 d2 d3 dv
    simp only [Function.comp_apply]
    generalize I.root (env "b" * t ^ 2) 2 = s at *
    field_simp
    rw [ss]
    ring
  clear d1 d2 d3 dv
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (generalize I.root (env "b" * t ^ 2) 2 = s at *
     generalize I.root (-1 + env "b" * t ^ 2) 2 = r at *
     field_simp)

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_subst (.realWith E) (InvCalc.realWith E) openMaps_real⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_subst (.complexWith E) (InvCalc.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S7_1_6
