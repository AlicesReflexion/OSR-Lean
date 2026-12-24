module

public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Trigonometric bases vary

The functions `sin`, `cos`, `tan`, `cot`, `sec` and `csc` of `a + b x` with `b ≠ 0`, and powers of
them, vary where they have a value.  So the branch cut of a base with such a term is thin. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : Ext ℂ} {t a b : ℂ}

local notation "J" => Interp.complex.withExt E

theorem varies_sine (hb : b ≠ 0) : Varies t fun v => (J).sin (a + b * v) := varies_sin a hb t

theorem varies_cosine (hb : b ≠ 0) : Varies t fun v => (J).cos (a + b * v) := varies_cos a hb t

theorem varies_tangent (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).tanDefined (a + b * v)) :
    Varies t fun v => (J).tan (a + b * v) := by
  have F := FunCalc.complexWith E
  refine ⟨_, nhdsWithin_le_nhds (hd.mono fun v hv =>
    ⟨(FnDeriv.tan F hv rfl).1.comp v (hasDerivAt_phase a b v), mul_ne_zero ?_ hb⟩)⟩
  have h0 := F.tan_ne _ hv
  have h1 := F.sq (a + b * v)
  change 1 + (J).tan (a + b * v) ^ 2 ≠ 0
  rw [F.tan_eq]
  intro h
  field_simp at h
  exact one_ne_zero (by linear_combination h - h1)

theorem varies_cotangent (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .cot (a + b * v)) :
    Varies t fun v => (J).fn .cot (a + b * v) := by
  have F := FunCalc.complexWith E
  refine ⟨_, nhdsWithin_le_nhds (hd.mono fun v hv =>
    ⟨(FnDeriv.cot F hv rfl).1.comp v (hasDerivAt_phase a b v), mul_ne_zero ?_ hb⟩)⟩
  have h0 := F.cot_ne _ hv
  have h1 := F.sq (a + b * v)
  change -(1 + (J).fn .cot (a + b * v) ^ 2) ≠ 0
  rw [F.cot_eq]
  intro h
  field_simp at h
  exact one_ne_zero (by linear_combination -h - h1)

theorem varies_secant (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .sec (a + b * v)) :
    Varies t fun v => (J).fn .sec (a + b * v) := by
  have F := FunCalc.complexWith E
  refine ⟨_, ((hd.filter_mono nhdsWithin_le_nhds).and (F.sin_isolated a hb t)).mono fun v hv =>
    ⟨(FnDeriv.sec F hv.1 rfl).1.comp v (hasDerivAt_phase a b v), mul_ne_zero ?_ hb⟩⟩
  have h0 := F.sec_ne _ hv.1
  change (J).fn .sec (a + b * v) * (J).tan (a + b * v) ≠ 0
  rw [F.sec_eq, F.tan_eq]
  exact mul_ne_zero (inv_ne_zero h0) (mul_ne_zero hv.2 (inv_ne_zero h0))

theorem varies_cosecant (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .csc (a + b * v)) :
    Varies t fun v => (J).fn .csc (a + b * v) := by
  have F := FunCalc.complexWith E
  refine ⟨_, ((hd.filter_mono nhdsWithin_le_nhds).and (F.cos_isolated a hb t)).mono fun v hv =>
    ⟨(FnDeriv.csc F hv.1 rfl).1.comp v (hasDerivAt_phase a b v), mul_ne_zero ?_ hb⟩⟩
  have h0 := F.csc_ne _ hv.1
  change -((J).fn .csc (a + b * v) * (J).fn .cot (a + b * v)) ≠ 0
  rw [F.csc_eq, F.cot_eq]
  exact neg_ne_zero.2 (mul_ne_zero (inv_ne_zero h0) (mul_ne_zero hv.2 (inv_ne_zero h0)))

/-- A power of a base that varies. -/
theorem Varies.power {f : ℂ → ℂ} {n : ℂ} (h : Varies t f) (hn : n ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (f v) n) :
    Varies t fun v => (PowerExt.complexWith E).pow (f v) n :=
  h.pow hn hd

end OSR.Toolkit
